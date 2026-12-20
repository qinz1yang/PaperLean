"""Deterministic proof adaptation and verification ladders.

Edits use PaperLean IR (`pl-explicit-ir/1`, `pl-dag-ir/1`) and generic Lean 4
syntax features. The project runner can independently check Stock acceptance.
"""

from __future__ import annotations

from collections.abc import Callable
import hashlib
import importlib
import inspect
import json
import math
import os
from pathlib import Path
import subprocess
import tempfile
import time
from typing import Any

from pl_adapter import edge_fixes_v3 as edge
from pl_adapter.ir import (
    ByteSpan,
    DAGDecl,
    ExplicitDecl,
    IRValidationError,
    InvariantViolationError,
    ValidatedDAGIR,
    ValidatedExplicitIR,
    canonical_json_dumps,
    count_forbidden_constructs,
    sha256_bytes,
    tokenize_lean,
    validate_byte_span,
    validate_dag_ir,
    validate_explicit_ir,
    verify_adaptation_invariants,
)

ExplicitizerFn = Callable[[str, dict[str, Any]], tuple[str, dict[str, Any]]]
DAGCompressorFn = Callable[..., tuple[str, dict[str, Any]]]
VerifyFn = Callable[[bytes], tuple[bool, list[dict[str, Any]], float]]

VALID_MODES = ("auto", "explicit-only", "dag-fallback", "dag-only")

_PROOF_KINDS = frozenset({"theorem", "lemma"})

_HEAVY_ELAB_TACTICS = frozenset(
    {
        "ring_nf",
        "ring",
        "simp_rw",
        "simpa",
        "field_simp",
        "norm_num",
        "linarith",
        "nlinarith",
        "polyrith",
        "positivity",
        "omega",
        "aesop",
        "decide",
        "erw",
        "conv",
        "continuity",
        "measurability",
        "fun_prop",
        "gcongr",
        "abel",
        "group",
    }
)

_SIMP_FAMILY_TACTICS = frozenset({"simp", "simpa", "dsimp"})


def _load_explicitizer() -> ExplicitizerFn:
    try:
        mod = importlib.import_module("pl_adapter.explicitizer")
    except ImportError as exc:
        raise RuntimeError(
            "Could not import pl_adapter.explicitizer; ensure E1 module is installed on PYTHONPATH"
        ) from exc
    fn = getattr(mod, "apply_explicitizer", None)
    if not callable(fn):
        raise RuntimeError("pl_adapter.explicitizer does not define callable apply_explicitizer")
    return fn


def _load_dag_compressor() -> DAGCompressorFn:
    try:
        mod = importlib.import_module("pl_adapter.dag_compressor")
    except ImportError as exc:
        raise RuntimeError(
            "Could not import pl_adapter.dag_compressor; ensure E2 module is installed on PYTHONPATH"
        ) from exc
    fn = getattr(mod, "apply_dag_compressor", None)
    if not callable(fn):
        raise RuntimeError("pl_adapter.dag_compressor does not define callable apply_dag_compressor")
    return fn


def _normalize_pass_return(res: Any, *, pass_name: str) -> tuple[str, dict[str, Any]]:
    if not isinstance(res, tuple) or len(res) != 2:
        raise RuntimeError(f"{pass_name} must return (new_source: str, stats: dict)")
    new_src, raw_stats = res
    if not isinstance(new_src, str):
        raise RuntimeError(f"{pass_name} returned non-str new_source ({type(new_src).__name__})")
    if raw_stats is None:
        stats: dict[str, Any] = {}
    elif isinstance(raw_stats, dict):
        stats = dict(raw_stats)
    else:
        raise RuntimeError(f"{pass_name} returned non-dict stats ({type(raw_stats).__name__})")
    return new_src, stats


def _invoke_explicitizer(
    fn: ExplicitizerFn,
    source: str,
    explicit_ir: dict[str, Any],
) -> tuple[str, dict[str, Any]]:
    return _normalize_pass_return(fn(source, explicit_ir), pass_name="apply_explicitizer")


def _invoke_dag_compressor(
    fn: DAGCompressorFn,
    source: str,
    explicit_ir: dict[str, Any],
    dag_ir: dict[str, Any],
    *,
    decl_filter: set[str] | None = None,
) -> tuple[str, dict[str, Any]]:
    sig = inspect.signature(fn)
    accepts_filter = "decl_filter" in sig.parameters or any(
        p.kind == inspect.Parameter.VAR_KEYWORD for p in sig.parameters.values()
    )
    if accepts_filter:
        res = fn(source, explicit_ir, dag_ir, decl_filter=decl_filter)
    else:
        filtered_dag = dict(dag_ir)
        if decl_filter is not None and "declarations" in filtered_dag:
            raw_decls = filtered_dag["declarations"]
            if isinstance(raw_decls, list):
                filtered_dag["declarations"] = [
                    d for d in raw_decls if isinstance(d, dict) and d.get("name") in decl_filter
                ]
            elif isinstance(raw_decls, dict):
                filtered_dag["declarations"] = {
                    k: v for k, v in raw_decls.items() if k in decl_filter
                }
        res = fn(source, explicit_ir, filtered_dag)
    return _normalize_pass_return(res, pass_name="apply_dag_compressor")


def _extract_edit_spans(stats: dict[str, Any], max_byte: int) -> list[ByteSpan]:
    raw_edits = stats.get("edits")
    if not isinstance(raw_edits, list):
        return []
    spans: list[ByteSpan] = []
    for item in raw_edits:
        if not isinstance(item, dict):
            continue
        raw_sp = item.get("span")
        if raw_sp is None and "start" in item and "end" in item:
            raw_sp = [item["start"], item["end"]]
        if raw_sp is not None:
            try:
                spans.append(
                    validate_byte_span(raw_sp, field_name="edit.span", max_byte=max_byte)
                )
            except IRValidationError:
                continue
    spans.sort()
    return spans


def _span_covered(target: ByteSpan, edit_spans: list[ByteSpan]) -> bool:
    return any(
        ed.contains(target) or target.contains(ed) or ed.overlaps(target)
        for ed in edit_spans
    )


def _extract_single_span_replacement(
    orig_bytes: bytes,
    cand_bytes: bytes,
    proof_span: ByteSpan,
) -> bytes | None:
    """Extract candidate replacement bytes for proof_span; return None if outside bytes changed."""
    prefix_len = proof_span.start
    suffix_len = len(orig_bytes) - proof_span.end
    if len(cand_bytes) < prefix_len + suffix_len:
        return None
    if cand_bytes[:prefix_len] != orig_bytes[:prefix_len]:
        return None
    if suffix_len > 0 and cand_bytes[len(cand_bytes) - suffix_len :] != orig_bytes[proof_span.end :]:
        return None
    repl = cand_bytes[prefix_len : len(cand_bytes) - suffix_len]
    try:
        repl_text = repl.decode("utf-8")
    except UnicodeDecodeError:
        return None
    repl_tokens = tokenize_lean(repl_text)
    if any(v > 0 for v in count_forbidden_constructs(repl_tokens).values()):
        return None
    if any(t.kind == "ident" and t.text == "set_option" for t in repl_tokens):
        return None
    return repl


def _apply_proof_edits(
    source: bytes, proof: ByteSpan, edits: list[tuple[ByteSpan, bytes]]
) -> bytes | None:
    """Splice disjoint edits in original UTF-8 coordinates, preserving insertion order."""
    out = bytearray()
    cursor = proof.start
    for span, replacement in sorted(edits, key=lambda item: item[0]):
        if not proof.contains(span) or span.start < cursor:
            return None
        out.extend(source[cursor:span.start])
        out.extend(replacement)
        cursor = span.end
    out.extend(source[cursor:proof.end])
    return bytes(out)


def _compose_subproofs(
    source: bytes,
    proof: ByteSpan,
    explicit: bytes,
    exp_stats: dict[str, Any],
    dag: bytes,
    subproofs: list[dict[str, Any]],
) -> tuple[bytes, list[dict[str, Any]]] | None:
    """Combine only edit sets that reproduce both independent passes byte for byte."""
    records = exp_stats.get("edits")
    if not isinstance(records, list) or not records or not subproofs:
        return None

    def edits_for(
        items: list[dict[str, Any]], field: str, result: bytes
    ) -> list[tuple[ByteSpan, bytes]] | None:
        edits: list[tuple[ByteSpan, bytes]] = []
        for item in items:
            if not isinstance(item, dict):
                return None
            try:
                span = validate_byte_span(item.get("span"), field_name="edit.span", max_byte=proof.end)
            except IRValidationError:
                return None
            if not proof.contains(span):
                return None
            text = item.get(field)
            if isinstance(text, str) and text:
                repl = text.encode("utf-8")
            elif len(items) == 1:
                # With a single edit, matching prefix and suffix uniquely identify its bytes.
                begin = span.start - proof.start
                repl = result[begin:len(result) - (proof.end - span.end)]
            else:
                return None
            edits.append((span, repl))
        return edits if _apply_proof_edits(source, proof, edits) == result else None

    inner = edits_for(subproofs, "rendered_replacement", dag)
    if inner and any("wrap_start" in item for item in records):
        from pl_adapter.explicitizer import expand_splices, splice_conflict

        # Validate the full explicitizer proposal before interleaving its
        # paired delimiters with the independently replayed DAG edits.
        if _apply_proof_edits(source, proof, expand_splices(records)) != explicit:
            return None
        kept = [item for item in records if not any(
            splice_conflict(item, {"span": span.to_list()}) for span, _ in inner
        )]
        combined = _apply_proof_edits(source, proof, expand_splices(kept) + inner)
        if combined is None or combined in (dag, explicit, proof.slice_bytes(source)):
            return None
        return combined, kept
    outer = edits_for(records, "replacement", explicit)
    if not inner or not outer:
        return None
    # An insertion at a tactic's start precedes its replacement. Insertions
    # strictly inside it (e.g. named arguments) disappear with the old tactic.
    kept_indices = [
        i for i, (span, repl) in enumerate(outer)
        if all(span.end <= sub.start or sub.end <= span.start for sub, _ in inner)
    ]
    if not kept_indices:
        return None
    combined = _apply_proof_edits(source, proof, [outer[i] for i in kept_indices] + inner)
    if combined is None or combined in (dag, explicit, proof.slice_bytes(source)):
        return None
    return combined, [records[i] for i in kept_indices]


def _analyze_proof_syntax_features(proof_bytes: bytes, decl: ExplicitDecl) -> dict[str, Any]:
    proof_text = proof_bytes.decode("utf-8", errors="replace")
    toks = tokenize_lean(proof_text)
    heavy_hits: set[str] = set()
    simp_count = 0
    has_local_let = False
    for tok in toks:
        if tok.kind != "ident":
            continue
        base = tok.text.split(".")[-1]
        if base in _HEAVY_ELAB_TACTICS or tok.text in _HEAVY_ELAB_TACTICS:
            heavy_hits.add(base)
        if base in _SIMP_FAMILY_TACTICS:
            simp_count += 1
        if tok.text in ("let", "letI"):
            has_local_let = True

    for step in decl.tactic_steps:
        hk = step.head_kind.rsplit(".", 1)[-1].strip("«»").lower().replace("_", "")
        hk = hk.removeprefix("tactic")
        for tac in _HEAVY_ELAB_TACTICS:
            if tac.replace("_", "") == hk:
                heavy_hits.add(tac)
        if hk in _SIMP_FAMILY_TACTICS:
            simp_count = max(simp_count, 1)

    return {
        "heavy_tactics": tuple(sorted(heavy_hits)),
        "has_heavy_tactic": bool(heavy_hits),
        "has_local_let": has_local_let,
        "simp_count": simp_count,
    }


def _should_select_dag(
    *,
    mode: str,
    decl: ExplicitDecl,
    dag_decl: DAGDecl | None,
    exp_changed: bool,
    exp_edit_spans: list[ByteSpan],
    syntax_features: dict[str, Any],
) -> tuple[bool, str]:
    """Determine purely from PaperLean IR + generic Lean syntax whether to invoke DAG compression."""
    dag_available = dag_decl is not None and dag_decl.has_proof
    if mode == "explicit-only":
        return False, "mode_explicit_only"
    if not dag_available:
        return False, "dag_unavailable"
    if mode == "dag-only":
        return True, "mode_dag_only"

    has_mentions_local_let = any(
        any(si.get("mentions_local_let") for si in app.synthesized_instances)
        for app in decl.implicit_apps
    )

    if exp_edit_spans:
        unresolved_non_whnf = sum(
            1 for b in decl.non_whnf_fixed_binders if not _span_covered(b.span, exp_edit_spans)
        )
        unresolved_let_inst = sum(
            1
            for app in decl.implicit_apps
            if any(si.get("mentions_local_let") for si in app.synthesized_instances)
            and not _span_covered(app.span, exp_edit_spans)
        )
        unresolved_unsafe_holes = sum(
            1 for h in decl.holes if not h.safe and not _span_covered(h.span, exp_edit_spans)
        )
    elif exp_changed:
        # Explicitizer modified proof text without itemized edit spans; treat safe sites as addressed
        # while unsafe / non-whnf sites remain conservative risk signals.
        unresolved_non_whnf = len(decl.non_whnf_fixed_binders)
        unresolved_let_inst = sum(
            1
            for app in decl.implicit_apps
            if not app.safe and any(si.get("mentions_local_let") for si in app.synthesized_instances)
        )
        unresolved_unsafe_holes = sum(1 for h in decl.holes if not h.safe)
    else:
        unresolved_non_whnf = len(decl.non_whnf_fixed_binders)
        unresolved_let_inst = sum(
            1
            for app in decl.implicit_apps
            if any(si.get("mentions_local_let") for si in app.synthesized_instances)
        )
        unresolved_unsafe_holes = sum(1 for h in decl.holes if not h.safe)

    hb_ratio = decl.hb_ratio
    max_step_hb_ratio = (
        max((s.hb_delta / decl.hb_max for s in decl.tactic_steps), default=0.0)
        if decl.hb_max > 0
        else 0.0
    )
    has_heavy_tactic = bool(syntax_features["has_heavy_tactic"])
    has_local_let = bool(syntax_features.get("has_local_let", False))
    simp_count = int(syntax_features["simp_count"])

    if mode == "dag-fallback":
        if (
            decl.is_by_tactic
            or not exp_changed
            or unresolved_non_whnf > 0
            or unresolved_let_inst > 0
            or unresolved_unsafe_holes > 0
            or hb_ratio > 0.0
        ):
            return True, "dag_fallback_eligible"
        return False, "dag_fallback_kept_explicit"

    # mode == "auto": strictly general PaperLean IR & generic syntax elaboration-risk triggers.
    if hb_ratio >= 0.04 or max_step_hb_ratio >= 0.04 or decl.hb_used >= 12000:
        return True, "heartbeat_budget_risk"

    if has_heavy_tactic:
        return True, "heavy_elaboration_tactic"

    if len(decl.non_whnf_fixed_binders) >= 1 or unresolved_non_whnf >= 1:
        return True, "non_whnf_fixed_binders"

    if (decl.is_by_tactic and has_local_let) or has_mentions_local_let or unresolved_let_inst >= 1:
        return True, "local_let_or_instance_risk"

    if simp_count >= 2 or unresolved_unsafe_holes >= 1:
        return True, "tactic_or_unsafe_hole_risk"

    if dag_decl and any(n.get("whnf_fixed_type") and n.get("refcount", 0) >= 2
                        for n in dag_decl.raw.get("nodes", [])):
        return True, "shared_proof_nodes"

    return False, "explicitizer_sufficient"


def _build_line_byte_offsets(text: str) -> tuple[list[str], list[int]]:
    """Return (lines_without_eol, utf8_start_byte_offsets) for O(1) diagnostic position mapping."""
    parts = text.split("\n")
    offsets: list[int] = [0]
    acc = 0
    for seg in parts:
        acc += len(seg.encode("utf-8")) + 1
        offsets.append(acc)
    return parts, offsets


def _diag_pos_to_byte_offset(
    lines: list[str],
    offsets: list[int],
    total_bytes: int,
    pos_obj: Any,
) -> int | None:
    if not isinstance(pos_obj, dict):
        return None
    raw_l = pos_obj.get("line")
    raw_c = pos_obj.get("column", 0)
    if not isinstance(raw_l, int) or isinstance(raw_l, bool):
        return None
    if not isinstance(raw_c, int) or isinstance(raw_c, bool):
        raw_c = 0
    if not lines:
        return 0
    idx = raw_l - 1
    if idx < 0:
        idx = 0
    elif idx >= len(lines):
        idx = len(lines) - 1
    seg = lines[idx]
    col_clamped = max(0, min(raw_c, len(seg)))
    byte_pos = offsets[idx] + len(seg[:col_clamped].encode("utf-8"))
    return max(0, min(byte_pos, total_bytes))


def _parse_paperlean_json_errors(stdout: str) -> list[dict[str, Any]]:
    errors: list[dict[str, Any]] = []
    # JSONL is delimited by LF. Unicode line separators can occur in strings.
    for raw_seg in stdout.split("\n"):
        s = raw_seg.strip()
        if s.startswith("{") and s.endswith("}"):
            try:
                obj = json.loads(s)
            except json.JSONDecodeError:
                continue
            if isinstance(obj, dict) and obj.get("severity") == "error":
                errors.append(
                    {
                        "pos": obj.get("pos"),
                        "data": str(obj.get("data") or "").strip(),
                    }
                )
    return errors


# PaperLean 0.2.6–0.2.8 Linux releases used for extraction. The small Lean
# launcher delegates to shared objects, so a launcher fingerprint alone is
# insufficient. Validate without executing even a version probe against an
# untrusted path.
_PAPERLEAN_RELEASE = {
    "bin/lean": "69a3f18d945802362f4e437aab9c9b07ec6e84823bda0b813c6f7be7f750d330",
    "lib/lean/libInit_shared.so": "eeedc97ceed1a50fbc88d1fbbae0a50e4771b2187aa55730937f82dee9985dcc",
    "lib/lean/libleanshared_2.so": "f98feef07ea4ae2ea88295ae465d6d640a443880d1255a0b25acdf7567ccf060",
    "lib/lean/libleanshared_1.so": "9950455d80c620fcacc4e22a4c3490a78020f1880a1fd4f88bc39cf187ec5be8",
    "lib/lean/libleanshared.so": "3ccb1c7c1040bae9e35531134fe0f8a16f0a5ef5df88d9d0de56cf2f3e25f9a9",
}
_PAPERLEAN_ALLOWED_DIGESTS = {
    rel: (
        frozenset({
            expected,
            "9d29e6d2be6810f3186e5227103067e56853fda06cc8e1ebcf43239c1a0a6d04",
        })
        if rel == "lib/lean/libleanshared.so"
        else frozenset({expected})
    )
    for rel, expected in _PAPERLEAN_RELEASE.items()
}


def _validate_paperlean_binary(paperlean_bin: Path) -> Path:
    """Accept only the pinned PaperLean launcher and its matching runtime."""
    try:
        binary = paperlean_bin.resolve(strict=True)
        if (
            binary.parts[-2:] != ("bin", "lean")
            or {".elan", "toolchains"}.intersection((*paperlean_bin.parts, *binary.parts))
            or not os.access(binary, os.X_OK)
        ):
            raise ValueError(f"Refusing non-PaperLean verifier path: {paperlean_bin}")
        root = binary.parent.parent
        for rel, allowed in _PAPERLEAN_ALLOWED_DIGESTS.items():
            path = root / rel
            if not path.is_file() or path.resolve(strict=True) != path:
                raise ValueError(f"Missing or redirected PaperLean release file: {rel}")
            with path.open("rb") as stream:
                digest = hashlib.file_digest(stream, "sha256").hexdigest()
            if digest not in allowed:
                raise ValueError(f"PaperLean fingerprint mismatch: {rel}")
        return binary
    except OSError as exc:
        raise ValueError(f"Cannot validate PaperLean verifier: {exc}") from exc


def _stage_verification_candidate(directory: Path, candidate: bytes,
                                  source_path: Path | None, cwd: Path | None) -> Path:
    if source_path is None:  # In-memory input or generated extractor driver.
        candidate.decode("utf-8")
        path = directory / "AdaptedModule.lean"
        path.write_bytes(candidate)
        return path
    root = (cwd or Path.cwd()).resolve(strict=True)
    source = root / source_path
    if not source.is_relative_to(root):
        # A prebuilt Lake workspace can be distinct from the source tree.
        root = next((p for p in source.parents if (p / "lakefile.toml").is_file()
                     or (p / "lakefile.lean").is_file()), source.parent)
    return edge.stage_candidate(directory, candidate, root=root, relative=source.relative_to(root))


def _make_paperlean_verifier(
    *,
    paperlean_bin: Path,
    setup_json: Path,
    cwd: Path | None = None,
    timeout_s: float | None = None,
    source_path: Path | None = None,
    lean_path: str | None = None,
    scratch: Path | None = None,
    effective_env: dict[str, str] | None = None,
) -> Callable[..., tuple[bool, list[dict[str, Any]], float]]:
    bin_str = str(_validate_paperlean_binary(paperlean_bin))
    if not setup_json.is_file():
        raise ValueError(f"Missing PaperLean module setup: {setup_json}")
    if timeout_s is not None and (not math.isfinite(timeout_s) or timeout_s <= 0):
        raise ValueError("PaperLean timeout must be finite and positive")
    # Prevent the dynamic loader from substituting a different compiler.
    env = {k: v for k, v in os.environ.items() if not k.startswith("LD_")}
    root = Path(bin_str).parent.parent
    if any(c in str(root) for c in (":", ";", "$")):
        raise ValueError("Invalid PaperLean runtime path")
    env["LD_LIBRARY_PATH"] = str(root / "lib/lean")
    env["LEAN_SYSROOT"] = str(root)
    if lean_path is not None:
        env["LEAN_PATH"] = lean_path
    env["PATH"] = os.pathsep.join((str(root / "bin"), os.defpath))
    # An inherited destination would race between workers and record the
    # extractor drivers themselves. Only the original-source probe gets one.
    for key in ("PAPERLEAN_HEARTBEATS_FILE", "PAPERLEAN_HEARTBEATS_KEY",
                "PAPERLEAN_HEARTBEATS_OPTIONAL"):
        env.pop(key, None)
    if effective_env is not None:
        effective_env.update(env)

    def _verify(candidate_bytes: bytes, *, module_setup: Path = setup_json,
                source_path: Path | None = source_path,
                baseline_s: float | None = None,
                heartbeat: tuple[Path, str] | None = None,
                extraction: tuple[Path, Path, Path, Path | None] | None = None
                ) -> tuple[bool, list[dict[str, Any]], float]:
        t0 = time.monotonic()
        watchdog = timeout_s
        if watchdog is None or baseline_s is not None:
            watchdog = edge.verification_timeout(baseline_s, floor_s=watchdog or 300)
        setup_str = str(module_setup.absolute())
        child_env = env.copy()
        if heartbeat is not None:
            child_env["PAPERLEAN_HEARTBEATS_FILE"] = str(heartbeat[0])
            child_env["PAPERLEAN_HEARTBEATS_KEY"] = heartbeat[1]
        if extraction is not None:
            # Paths are data, never interpolated in the extractor's Lean source.
            for key, value in zip(("SETUP", "SOURCE", "IR", "OLEAN"), extraction):
                child_env["PL_ADAPTER_" + key] = str(value) if value else ""
        with tempfile.TemporaryDirectory(prefix="pl-adapter-verify-", dir=scratch) as tmpdir:
            tmp_file = _stage_verification_candidate(Path(tmpdir), candidate_bytes, source_path, cwd)
            cmd = [
                bin_str,
                "--setup",
                setup_str,
                "--json",
                str(tmp_file),
            ]
            try:
                proc = subprocess.run(
                    cmd,
                    cwd=cwd,
                    env=child_env,
                    stdin=subprocess.DEVNULL,
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                    errors="strict",
                    check=False,
                    timeout=watchdog,
                )
            except UnicodeDecodeError as exc:
                raise RuntimeError("Invalid UTF-8 from PaperLean") from exc
            except subprocess.TimeoutExpired as exc:
                # Wall-clock load must never influence which edits survive.
                raise RuntimeError("PaperLean verification timed out") from exc
            if proc.returncode < 0:
                raise RuntimeError(f"PaperLean terminated by signal {-proc.returncode}")
            if "PANIC at " in proc.stderr or "PANIC at " in proc.stdout:
                raise RuntimeError("PaperLean panic during verification")
            wall_s = time.monotonic() - t0
            errors = _parse_paperlean_json_errors(proc.stdout) + _parse_paperlean_json_errors(proc.stderr)
            passed = proc.returncode == 0 and len(errors) == 0
            return passed, errors, wall_s

    return _verify


def _assemble_from_ladder(
    orig_bytes: bytes,
    top_decls: list[ExplicitDecl],
    ladders: list[list[dict[str, Any]]],
    state: list[int],
) -> tuple[bytes, list[tuple[int, int]]]:
    """Build candidate adapted_bytes and updated per-declaration [decl_start, decl_end] spans."""
    replacements: list[tuple[ByteSpan, bytes]] = []
    decl_new_spans: list[tuple[int, int]] = []
    cum_shift = 0
    for idx, decl in enumerate(top_decls):
        ps = decl.proof_span
        assert ps is not None
        chosen_bytes: bytes = ladders[idx][state[idx]]["bytes"]
        orig_proof_bytes = ps.slice_bytes(orig_bytes)
        delta = len(chosen_bytes) - len(orig_proof_bytes)
        new_ds = decl.decl_span.start + cum_shift
        new_de = decl.decl_span.end + cum_shift + delta
        decl_new_spans.append((new_ds, new_de))
        if chosen_bytes != orig_proof_bytes:
            replacements.append((ps, chosen_bytes))
        cum_shift += delta

    buf = bytearray(orig_bytes)
    for span, repl in sorted(replacements, key=lambda item: item[0].start, reverse=True):
        buf[span.start : span.end] = repl
    return bytes(buf), decl_new_spans


class PaperLeanVerificationError(RuntimeError):
    def __init__(self, message: str, summary: dict[str, Any]):
        super().__init__(message)
        self.summary = summary
        self.metrics: dict[str, Any] = {}


def _verify_and_refine_with_paperlean(
    *,
    orig_bytes: bytes,
    top_decls: list[ExplicitDecl],
    ladders: list[list[dict[str, Any]]],
    verify_fn: VerifyFn,
) -> tuple[list[int], dict[str, Any]]:
    """Bounded whole-module checks. Never publish a state that was not checked."""
    original = [len(items) - 1 for items in ladders]
    state = [0] * len(original)
    changed = sum(i > 0 for i in original)
    budget = (max(1, changed) - 1).bit_length() + 3
    checks: list[dict[str, Any]] = []
    rollbacks: list[dict[str, Any]] = []
    cache: dict[tuple[int, ...], tuple[bool, list[int]]] = {}
    summary = {
        "verify_enabled": True, "verify_calls": 0, "verify_budget": budget,
        "verify_passed": False, "verify_fallbacks": 0, "checks": checks,
        "changed_decls": changed, "rollbacks": rollbacks, "restorations": [],
    }
    best: list[int] | None = None

    def downgrade(indices: list[int], why: str) -> None:
        for i in indices:
            old = state[i]
            state[i] += 1
            rollbacks.append({
                "decl": top_decls[i].name, "check": len(checks), "reason": why,
                "from": ladders[i][old]["pass"], "to": ladders[i][state[i]]["pass"],
                "rule_ids": sorted({rid for edit in ladders[i][old]["stats"].get("edits", [])
                                    for rid in edit.get("rule_ids", [])}),
            })
        summary["verify_fallbacks"] = len(rollbacks)

    def check(trial: list[int]) -> tuple[bool, list[int]]:
        nonlocal best
        key = tuple(trial)
        if key in cache:
            return cache[key]
        assert len(checks) < budget
        data, spans = _assemble_from_ladder(orig_bytes, top_decls, ladders, trial)
        record = {
            "sha256": sha256_bytes(data), "passed": False, "diagnostics": [],
            "disabled": [top_decls[i].name for i, v in enumerate(trial) if v > state[i]],
        }
        checks.append(record)
        summary["verify_calls"] = len(checks)
        try:
            passed, errors, _ = verify_fn(data)
        except (OSError, RuntimeError) as exc:
            record["reason"] = str(exc)
            raise PaperLeanVerificationError(str(exc), summary) from exc
        passed = passed and not errors
        record["passed"] = passed
        blamed: dict[int, list[bool]] = {}
        if passed:
            if best is None or (sum(trial), trial) < (sum(best), best):
                best = trial.copy()
        else:
            lines, offsets = _build_line_byte_offsets(data.decode())
            for err in errors:
                pos = err.get("pos")
                addr = _diag_pos_to_byte_offset(lines, offsets, len(data), pos)
                unknown = "unknown constant" in str(err.get("data")).lower()
                idx = next((i for i, (s, e) in enumerate(spans)
                            if addr is not None and s <= addr < e), None)
                record["diagnostics"].append({
                    "decl": top_decls[idx].name if idx is not None else None,
                    "pos": pos, "kind": "unknown_constant" if unknown else "paperlean_error",
                })
                if idx is not None and trial[idx] < original[idx]:
                    blamed.setdefault(idx, []).append(unknown)
            record["diagnostics"].sort(key=canonical_json_dumps)
            if not errors:
                record["reason"] = "no_json_diagnostic"
        # Later unknown constants may just be cascading errors.
        primary = [i for i in sorted(blamed) if i == min(blamed) or not all(blamed[i])]
        cache[key] = passed, primary
        return passed, primary

    while True:
        passed, primary = check(state)
        if passed:
            break
        active = [i for i in range(len(state)) if state[i] < original[i]]
        if not active:
            raise PaperLeanVerificationError(
                "PaperLean verification failed even on unchanged source", summary)
        if len(checks) >= budget - int(best is None):
            if best is not None:
                # A successful probe is a certificate for that exact state only.
                for i, level in enumerate(best):
                    while state[i] < level:
                        downgrade([i], "verified_subset")
                    if state[i] > level:
                        summary["restorations"].append({
                            "decl": top_decls[i].name, "from": ladders[i][state[i]]["pass"],
                            "to": ladders[i][level]["pass"], "reason": "verified_subset",
                        })
                state = best
                break
            for i in active:
                while state[i] < original[i]:
                    downgrade([i], "verification_budget")
        elif primary:
            downgrade(primary, "paperlean_diagnostic")
        else:
            # Bisect unlocalized failures. Keep a verified subset as a safety
            # net, and reserve the last check for the original until then.
            suspects = active
            failing = state.copy()
            while len(suspects) > 1 and len(checks) < budget - 1 - int(best is None):
                mid = len(suspects) // 2
                left, right = suspects[:mid], suspects[mid:]
                probe = failing.copy()
                for i in right:
                    probe[i] += 1
                ok, blamed = check(probe)
                if ok:
                    suspects = right
                elif blamed:
                    suspects = blamed
                    break
                else:
                    failing, suspects = probe, left
            if len(suspects) > 1 and best is not None:
                suspects = [i for i in suspects if state[i] < best[i]] or suspects
                suspects = suspects[-1:]
            downgrade(suspects, "unlocalized_conflict")

    summary["verify_passed"] = True
    return state, summary


def _partition_top_level_decls(decls: tuple[ExplicitDecl, ...]) -> list[ExplicitDecl]:
    """Filter to theorem/lemma declarations with non-overlapping top-level proof_spans."""
    eligible = [
        d for d in decls if d.kind in _PROOF_KINDS and d.proof_span is not None
    ]
    eligible.sort(
        key=lambda d: (
            d.proof_span.start,  # type: ignore[union-attr]
            -(d.proof_span.end),  # type: ignore[union-attr]
            d.name,
        )
    )
    accepted: list[ExplicitDecl] = []
    for d in eligible:
        ps = d.proof_span
        assert ps is not None
        if accepted:
            prev_ps = accepted[-1].proof_span
            assert prev_ps is not None
            if prev_ps.contains(ps):
                # Subsumed inner declaration inside outer proof_span.
                continue
            if prev_ps.overlaps(ps):
                raise IRValidationError(
                    f"Overlapping sibling proof_spans in Explicit IR: "
                    f"{accepted[-1].name} {prev_ps.to_list()} vs {d.name} {ps.to_list()}"
                )
        accepted.append(d)
    return accepted


def _auto_dag_input(dag: DAGDecl, proof: ByteSpan) -> dict[str, Any] | None:
    """Keep the replay certificate tied to the exact declaration and complete splice set."""
    raw = dag.raw
    if dag.proof_span is not None and dag.proof_span != proof:
        return None
    whole = raw.get("whole_proof_available", True) and raw.get("replay_verified") is True
    subs = raw.get("subproofs", [])
    verified_subs = bool(subs) and all(
        sub.get("safe") is True and sub.get("replay_verified") is True for sub in subs
    )
    if not whole and not verified_subs:
        # Older node-only IR has no printed proof to replay. Pass the table
        # through to node consumers, with surface proof rendering disabled.
        if not dag.nodes or "replay_verified" in raw or raw.get("root_pp") or raw.get("root_explicit_pp"):
            return None
    return {
        **raw,
        "whole_proof_available": whole,
        "subproofs": subs if verified_subs else [],
    }


def adapt_source(
    source: str,
    explicit_ir: dict[str, Any],
    dag_ir: dict[str, Any] | None = None,
    *,
    mode: str = "auto",
    explicitizer_fn: ExplicitizerFn | None = None,
    verified_timeouts: frozenset[str] = frozenset(),
    dag_compressor_fn: DAGCompressorFn | None = None,
    verify_fn: VerifyFn | None = None,
    paperlean_verify_bin: Path | None = None,
    paperlean_setup_json: Path | None = None,
    paperlean_cwd: Path | None = None,
    paperlean_verify_timeout: float | None = None,
    paperlean_source_path: Path | None = None,
) -> tuple[str, dict[str, Any]]:
    """Run deterministic source adaptation on a single Lean module and return (adapted_source, metrics)."""
    if mode not in VALID_MODES:
        raise ValueError(f"Unsupported mode {mode!r}; expected one of {VALID_MODES}")
    if mode in ("dag-fallback", "dag-only") and dag_ir is None:
        raise IRValidationError(f"--dag-ir is required when --mode={mode}")
    if (paperlean_verify_bin is None) != (paperlean_setup_json is None):
        raise ValueError(
            "--paperlean-verify-bin and --paperlean-setup-json must be provided together"
        )

    if paperlean_verify_bin is not None:
        if verify_fn is not None:
            raise ValueError("Cannot override --paperlean-verify-bin with a verification callback")
        assert paperlean_setup_json is not None
        verify_fn = _make_paperlean_verifier(
            paperlean_bin=paperlean_verify_bin,
            setup_json=paperlean_setup_json,
            cwd=paperlean_cwd,
            timeout_s=paperlean_verify_timeout,
            source_path=paperlean_source_path,
        )

    orig_bytes = source.encode("utf-8")
    if isinstance(explicit_ir, dict) and "byte_coordinates" in explicit_ir:
        explicit_ir = edge.source_coordinates(explicit_ir, orig_bytes)
    if isinstance(dag_ir, dict) and "byte_coordinates" in dag_ir:
        dag_ir = edge.source_coordinates(dag_ir, orig_bytes)

    val_exp: ValidatedExplicitIR = validate_explicit_ir(
        explicit_ir, source_bytes=orig_bytes, verify_source_hash=True
    )
    rejected_proof_refs = {}
    if dag_ir is not None:
        dag_ir, rejected_proof_refs = edge.dag_candidates(dag_ir, orig_bytes)
    val_dag: ValidatedDAGIR | None = (
        validate_dag_ir(dag_ir, source_bytes=orig_bytes, verify_source_hash=True)
        if dag_ir is not None
        else None
    )

    top_decls = _partition_top_level_decls(val_exp.declarations)

    exp_fn: ExplicitizerFn | None = explicitizer_fn
    dag_fn: DAGCompressorFn | None = dag_compressor_fn

    if top_decls and mode != "dag-only" and exp_fn is None:
        exp_fn = _load_explicitizer()

    # Build deterministic ordered candidate ladders per declaration.
    ladders: list[list[dict[str, Any]]] = []
    decl_meta: list[dict[str, Any]] = []

    for decl in top_decls:
        ps = decl.proof_span
        assert ps is not None
        orig_proof_bytes = ps.slice_bytes(orig_bytes)
        single_exp_payload = {
            **explicit_ir,
            "declarations": [decl.raw],
        }

        exp_repl_bytes = orig_proof_bytes
        exp_stats: dict[str, Any] = {}
        exp_edit_spans: list[ByteSpan] = []

        if mode != "dag-only" and exp_fn is not None:
            exp_cand_src, exp_stats = _invoke_explicitizer(
                exp_fn, source, single_exp_payload
            )
            extracted = _extract_single_span_replacement(
                orig_bytes, exp_cand_src.encode("utf-8"), ps
            )
            if extracted is not None:
                exp_repl_bytes = extracted
                exp_edit_spans = _extract_edit_spans(exp_stats, len(orig_bytes))

        exp_changed = exp_repl_bytes != orig_proof_bytes
        syntax_feats = _analyze_proof_syntax_features(orig_proof_bytes, decl)
        dag_decl = val_dag.by_name.get(decl.name) if val_dag is not None else None

        want_dag, reason = _should_select_dag(
            mode=mode,
            decl=decl,
            dag_decl=dag_decl,
            exp_changed=exp_changed,
            exp_edit_spans=exp_edit_spans,
            syntax_features=syntax_feats,
        )

        # A fresh native timeout includes asynchronous elaboration. The
        # foreground allocation counter can cover only a small part of it.
        timed_out = decl.name in verified_timeouts
        if timed_out and mode == "auto" and dag_decl and dag_decl.has_proof:
            want_dag, reason = True, "verified_heartbeat_timeout"
        dag_extracted: bytes | None = None
        dag_stats: dict[str, Any] = {}
        composed_records: list[dict[str, Any]] = []
        conflicts: list[dict[str, Any]] = []

        dag_input = None
        if want_dag and dag_decl is not None:
            dag_input = _auto_dag_input(dag_decl, ps) if mode == "auto" else dag_decl.raw
            if dag_input is None:
                reason = "no_verified_dag"

        if decl.name in rejected_proof_refs:
            conflicts.append(dict(decl=decl.name, status="rejected", reason="transient_proof_reference",
                                  references=rejected_proof_refs[decl.name]))
        if dag_input is not None and dag_ir is not None:
            if dag_fn is None:
                dag_fn = _load_dag_compressor()
            dag_cand_src, dag_stats = _invoke_dag_compressor(
                dag_fn,
                source,
                single_exp_payload,
                {**dag_ir, "declarations": [dag_input]},
                decl_filter={decl.name},
            )
            cand_dag_bytes = _extract_single_span_replacement(
                orig_bytes, dag_cand_src.encode("utf-8"), ps
            )
            if cand_dag_bytes is not None and cand_dag_bytes != orig_proof_bytes:
                dag_extracted = cand_dag_bytes
                if exp_changed and dag_input.get("subproofs") and not any(
                    isinstance(e, dict) and e.get("kind") == "whole_dag_proof"
                    for e in dag_stats.get("edits", [])
                ):
                    composed = _compose_subproofs(
                        orig_bytes, ps, exp_repl_bytes, exp_stats, cand_dag_bytes,
                        dag_input["subproofs"],
                    )
                    if composed is not None:
                        merged, kept = composed
                        trial = orig_bytes[:ps.start] + merged + orig_bytes[ps.end:]
                        try:
                            verify_adaptation_invariants(orig_bytes, trial, explicit_ir=val_exp)
                        except InvariantViolationError:
                            conflicts.append({"decl": decl.name, "reason": "composition_invariant"})
                        else:
                            dag_extracted, composed_records = merged, kept
            else:
                reason = f"{reason}_dag_noop_fallback"

        # A subproof certificate is atomic. If even one of its true splice
        # sites loses the common priority ordering, retain the explicit edits
        # instead of applying an uncertified subset of the proof.
        if dag_extracted is not None and exp_changed:
            for proof_edit in dag_stats.get("edits", []):
                if "rule_id" not in proof_edit:
                    continue
                from pl_adapter.explicitizer import candidate_key
                for site in proof_edit["site_spans"]:
                    competing = [item for item in exp_stats.get("edits", [])
                                 if "rule_id" in item and item["span"][0] < site[1]
                                 and site[0] < item["span"][1]]
                    winner = min(competing, key=candidate_key, default=None)
                    if winner and candidate_key(winner) < candidate_key({**proof_edit, "span": site}):
                        conflicts.append({**proof_edit, "status": "rejected", "reason": "overlap",
                                          "winner_rule_id": winner["rule_id"],
                                          "winner_span": winner["span"]})
                        dag_extracted = None
                        reason = "explicit_rule_priority"
                        break

        ladder: list[dict[str, Any]] = []
        if dag_extracted is not None:
            ladder.append(
                {
                    "pass": "dag_compressor",
                    "bytes": dag_extracted,
                    "reason": reason,
                    "stats": dag_stats,
                    "composed_edits": len(composed_records),
                    "additional_edits": composed_records,
                }
            )
        if exp_changed and dag_extracted != exp_repl_bytes:
            ladder.append(
                {
                    "pass": "explicitizer",
                    "bytes": exp_repl_bytes,
                    "reason": f"{reason}_pl_verify_fallback_explicitizer" if ladder else reason,
                    "stats": exp_stats,
                }
            )
        # Reject a rendering that would hide a reified local dictionary again.
        # All surviving ladders have the same DAG -> explicit -> original order.
        hoists = [e for e in exp_stats.get("edits", [])
                  if e.get("kind") == "hoist_let_instance" and e not in composed_records]
        hoists.extend(e for e in exp_stats.get("candidates", [])
                      if e.get("kind") == "hoist_let_instance" and e.get("status") == "already_explicit")
        if mode == "auto" and dag_extracted is not None and hoists:
            ladder.pop(0)
            reason = "verified_local_instance"
            if ladder:
                ladder[0]["reason"] = reason
            conflicts.append({"decl": decl.name, "span": ps.to_list(),
                              "reason": "dag_would_hide_local_instance"})
        # RULE-LINT-001 outranks RULE-ELAB-001 even when whole-proof
        # replay is already in normal form. Printing a higher-order
        # argument as a lambda can introduce a non-fixed binder, causing
        # the next replay to erase the argument again. Preserve the
        # certified term only for this pure named-argument proposal.
        named = exp_stats.get("edits", [])
        if (mode == "auto" and exp_changed and dag_decl is not None
                and dag_decl.proof_span == ps and dag_decl.raw.get("replay_verified") is True
                and dag_decl.raw.get("whole_proof_available") is True
                and dag_decl.raw.get("rendered_proof") == orig_proof_bytes.decode()
                and named and all(e["kind"] == "named_implicit_fn_arg" for e in named)
                and any(t.text in {"fun", "λ"} for e in named
                        for t in tokenize_lean(e.get("replacement", "")))):
            reason = "preserve_replayed_term_without_lambda_binders"
            ladder = [item for item in ladder if item["pass"] != "explicitizer"]
            conflicts.extend({**e, "status": "rejected", "reason": reason} for e in named)
        # Avoid large expansions of inexpensive proofs. Keep higher-risk
        # declarations eligible for the full replay-verified byte budget.
        if mode == "auto" and not timed_out and decl.hb_ratio < 0.04 and decl.hb_used < 12000:
            growth = max(256, len(orig_proof_bytes) // 2)
            for item in ladder:
                if len(item["bytes"]) > len(orig_proof_bytes) + growth:
                    conflicts.append({"decl": decl.name, "pass": item["pass"],
                                      "span": ps.to_list(), "reason": "growth_limit"})
            ladder = [item for item in ladder if len(item["bytes"]) <= len(orig_proof_bytes) + growth]
            if not ladder and any(item["reason"] == "growth_limit" for item in conflicts):
                reason = "low_cost_proof_kept_compact"
        ladder.append(
            {
                "pass": "unchanged",
                "bytes": orig_proof_bytes,
                "reason": f"{reason}_pl_verify_fallback_unchanged" if ladder else reason,
                "stats": {},
            }
        )

        ladders.append(ladder)
        decl_meta.append(
            {
                "dag_decl": dag_decl,
                "exp_stats": exp_stats,
                "dag_stats": dag_stats,
                "conflicts": conflicts,
                "orig_proof_bytes": orig_proof_bytes,
            }
        )

    failure = None
    if verify_fn is not None:
        try:
            final_state, verify_summary = _verify_and_refine_with_paperlean(
                orig_bytes=orig_bytes, top_decls=top_decls, ladders=ladders, verify_fn=verify_fn,
            )
        except PaperLeanVerificationError as exc:
            # Collect candidate provenance even when no output can be certified.
            failure = exc
            final_state = [len(items) - 1 for items in ladders]
            verify_summary = exc.summary
    else:
        final_state = [0] * len(top_decls)
        verify_summary = {
            "verify_calls": 0,
            "verify_enabled": False,
            "verify_fallbacks": 0,
            "verify_passed": None,
        }

    replacements: list[tuple[ByteSpan, bytes]] = []
    per_decl_records: list[dict[str, Any]] = []
    total_candidates = 0
    total_transformed = 0
    explicitizer_applied_count = 0
    dag_applied_count = 0
    dag_nodes_total = 0
    dag_shared_nodes_total = 0

    for idx, decl in enumerate(top_decls):
        ps = decl.proof_span
        assert ps is not None
        meta = decl_meta[idx]
        orig_proof_bytes: bytes = meta["orig_proof_bytes"]
        exp_stats: dict[str, Any] = meta["exp_stats"]
        dag_decl: DAGDecl | None = meta["dag_decl"]
        selected = ladders[idx][final_state[idx]]
        chosen_pass: str = selected["pass"]
        chosen_bytes: bytes = selected["bytes"]
        chosen_reason: str = selected["reason"]
        chosen_stats: dict[str, Any] = selected["stats"]
        composed_edits = selected.get("composed_edits", 0)
        edits = chosen_stats.get("edits", []) + selected.get("additional_edits", [])
        candidates = [c for stats in (meta["dag_stats"], exp_stats)
                      for c in stats.get("candidates", [])]
        conflicts = meta["conflicts"] + [
            c for stats in (meta["dag_stats"], exp_stats) for c in stats.get("conflicts", [])
        ]
        if candidates:
            from pl_adapter.explicitizer import candidate_key
            candidates.sort(key=candidate_key)
        if chosen_pass == "dag_compressor":
            for edit in exp_stats.get("edits", []):
                if edit not in edits:
                    conflicts.append({**edit, "reason": "overlap", "winner": chosen_pass,
                                      "status": "rejected"})

        def describe(items: list[dict[str, Any]]) -> list[dict[str, Any]]:
            return [{k: v for k, v in item.items() if k not in {"replacement", "replay_hb_used"}}
                    for item in items]

        raw_exp_cand = int(exp_stats.get("candidate_sites", 0) or 0)
        raw_exp_trans = int(exp_stats.get("transformed_sites", 0) or 0)
        ir_sites = decl.candidate_site_count
        decl_dag_nodes = 0
        decl_dag_shared = 0

        if chosen_pass == "dag_compressor":
            dag_applied_count += 1
            if composed_edits:
                explicitizer_applied_count += 1
            raw_dag_cand = int(chosen_stats.get("candidate_sites", 0) or 0)
            raw_dag_trans = int(chosen_stats.get("transformed_sites", 0) or 0)
            dag_edits = chosen_stats.get("edits")
            is_whole_dag = isinstance(dag_edits, list) and any(
                isinstance(e, dict) and e.get("kind") == "whole_dag_proof" for e in dag_edits
            )
            inner = dag_decl.raw.get("subproofs", []) if dag_decl and not is_whole_dag else []
            decl_cand = max(1, ir_sites, raw_exp_cand, raw_dag_cand)
            if inner:
                # The compressor reports one accepted change per proof even
                # when the certificate covers several inner tactics.
                decl_trans = composed_edits + len(inner)
                decl_cand = max(decl_cand, decl_trans)
            elif is_whole_dag or raw_dag_trans == 0:
                decl_trans = decl_cand
            else:
                decl_trans = max(1, raw_dag_trans) if raw_dag_trans <= decl_cand else decl_cand
            if dag_decl is not None:
                if inner:
                    decl_dag_nodes = sum(len(sub.get("nodes") or []) for sub in inner)
                else:
                    decl_dag_nodes = len(dag_decl.nodes)
                decl_dag_shared = int(chosen_stats.get("total_shared_nodes", dag_decl.shared_node_count))
                dag_nodes_total += decl_dag_nodes
                dag_shared_nodes_total += decl_dag_shared
        elif chosen_pass == "explicitizer":
            explicitizer_applied_count += 1
            decl_trans = max(1, raw_exp_trans)
            decl_cand = max(decl_trans, ir_sites, raw_exp_cand)
        else:
            decl_cand = max(ir_sites, raw_exp_cand)
            decl_trans = 0

        total_candidates += decl_cand
        total_transformed += decl_trans

        if chosen_bytes != orig_proof_bytes:
            replacements.append((ps, chosen_bytes))

        per_decl_records.append(
            {
                "adapted_proof_bytes": len(chosen_bytes),
                "candidate_constructs": decl_cand,
                "chosen_pass": chosen_pass,
                "candidates": describe(candidates),
                "edits": describe(edits),
                "rule_ids": sorted({rid for edit in edits for rid in edit.get("rule_ids", [])}),
                "conflicts": describe(conflicts),
                "composed_explicitizer_edits": composed_edits,
                "dag_nodes": decl_dag_nodes,
                "dag_shared_nodes": decl_dag_shared,
                "heartbeat_triggers": [
                    name for name, hit in (("hb_ratio>=0.04", decl.hb_ratio >= 0.04),
                                           ("hb_used>=12000", decl.hb_used >= 12000)) if hit
                ],
                "name": decl.name,
                "orig_proof_bytes": len(orig_proof_bytes),
                "policy_reason": chosen_reason,
                "proof_span": ps.to_list(),
                "transformed_constructs": decl_trans,
            }
        )

    # Apply disjoint replacements in reverse byte order so offsets never drift.
    buf = bytearray(orig_bytes)
    for span, repl in sorted(replacements, key=lambda item: item[0].start, reverse=True):
        buf[span.start : span.end] = repl
    adapted_bytes = bytes(buf)

    # Enforce strict structural & safety invariants before returning or writing any file.
    verify_adaptation_invariants(orig_bytes, adapted_bytes, explicit_ir=val_exp)

    adapted_text = adapted_bytes.decode("utf-8")
    orig_byte_len = len(orig_bytes)
    adapted_byte_len = len(adapted_bytes)
    orig_line_cnt = len(source.splitlines())
    adapted_line_cnt = len(adapted_text.splitlines())

    byte_bloat_ratio = (
        round(adapted_byte_len / orig_byte_len, 6) if orig_byte_len > 0 else 1.0
    )
    line_bloat_ratio = (
        round(adapted_line_cnt / orig_line_cnt, 6) if orig_line_cnt > 0 else 1.0
    )
    transformation_rate = (
        round(total_transformed / total_candidates, 6) if total_candidates > 0 else 0.0
    )

    metrics: dict[str, Any] = {
        "adapted_bytes": adapted_byte_len,
        "adapted_lines": adapted_line_cnt,
        "adapted_sha256": sha256_bytes(adapted_bytes),
        "byte_bloat_ratio": byte_bloat_ratio,
        "candidate_constructs": total_candidates,
        "dag_declarations": dag_applied_count,
        "dag_nodes_total": dag_nodes_total,
        "dag_shared_nodes_total": dag_shared_nodes_total,
        "declarations_changed": len(replacements),
        "declarations_total": len(top_decls),
        "explicitizer_declarations": explicitizer_applied_count,
        "line_bloat_ratio": line_bloat_ratio,
        "mode": mode,
        "orig_bytes": orig_byte_len,
        "orig_lines": orig_line_cnt,
        "orig_sha256": sha256_bytes(orig_bytes),
        "paperlean_verify": verify_summary,
        "per_declaration": per_decl_records,
        "transformation_rate": transformation_rate,
        "transformed_constructs": total_transformed,
    }
    if failure is not None:
        failure.metrics = metrics
        raise failure
    return adapted_text, metrics
