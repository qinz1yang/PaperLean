"""Boundary adapters for Lean frontend byte positions, verifier IO and ExplicitIR.

Use frontend_driver on the *tool* before compiling it. Decode its output with
source_coordinates before giving it to any span consumer. Never repair a
legacy CRLF extraction in place: it already sliced incorrect text in Lean.
"""

from __future__ import annotations

import math
import re
from bisect import bisect_left
from collections.abc import Callable
from pathlib import Path
from typing import Any

from .ir import (
    DAG_IR_FORMAT,
    EXPLICIT_IR_FORMAT,
    IRValidationError,
    canonical_json_dumps,
    sha256_bytes,
    validate_dag_ir,
    validate_explicit_ir,
)

Json = dict[str, Any]
Verdict = tuple[bool, list[Json], float]
Verify = Callable[[bytes], Verdict]
_COORDS = "lean-crlfToLf-utf8/1"
_SPANS = {"decl_span", "proof_span", "span", "in_tactic_span"}


def frontend_driver(tool: bytes) -> bytes:
    """Build a private extractor driver without rewriting the input Lean file.

    Both v2 extractors slice rawBytes using positions from mkInputContext.
    Bind rawBytes to the same LF view and mark the coordinate space, keeping
    sha256sum and the filename bound to the *original*. Fail closed on drift.
    """
    raw = b"let rawBytes := input.toUTF8"
    sha = b'("source_sha256", toJson srcSha),'
    if (
        tool.count(raw) != 1
        or tool.count(sha) != 1
        or b"Parser.mkInputContext input srcPath" not in tool
    ):
        raise ValueError("unrecognized Lean frontend driver")
    marked = sha + b'\n      ("byte_coordinates", toJson "' + _COORDS.encode() + b'"),'
    return tool.replace(raw, b"let rawBytes := input.crlfToLf.toUTF8").replace(sha, marked)


def source_coordinates(payload: Json, source: bytes) -> Json:
    """Translate half-open parser spans, including nested edits, exactly once."""
    if not isinstance(payload, dict) or payload.get("byte_coordinates") != _COORDS:
        raise IRValidationError("missing parser coordinates, re-extract with frontend_driver")
    if payload.get("source_sha256") != sha256_bytes(source):
        raise IRValidationError("IR source hash mismatch")
    source.decode("utf-8")
    # A normalized LF at p accounts for one extra input byte only *after* p.
    lost = [m.start() - i for i, m in enumerate(re.finditer(b"\r\n", source))]
    size = len(source) - len(lost)

    def offset(pos: int) -> int:
        if type(pos) is not int or not 0 <= pos <= size:
            raise IRValidationError(f"invalid parser byte position {pos!r}")
        raw = pos + bisect_left(lost, pos)
        if raw < len(source) and source[raw] & 0xC0 == 0x80:
            raise IRValidationError(f"split UTF-8 character at source byte {raw}")
        return raw

    def convert(value: Any, key: str = "") -> Any:
        if key in _SPANS:
            if value is None and key in {"proof_span", "in_tactic_span"}:
                return None
            if not isinstance(value, list) or len(value) != 2:
                raise IRValidationError(f"invalid parser {key}")
            start, end = map(offset, value)
            if start > end:
                raise IRValidationError(f"reversed parser {key}")
            return [start, end]
        if key == "head_end":
            return offset(value)
        if isinstance(value, dict):
            return {k: convert(v, k) for k, v in value.items()}
        if isinstance(value, list):
            return [convert(v) for v in value]
        return value

    result = convert(payload)
    del result["byte_coordinates"]
    if result.get("format") == EXPLICIT_IR_FORMAT:
        validate_explicit_ir(result, source_bytes=source)
    elif result.get("format") == DAG_IR_FORMAT:
        validate_dag_ir(result, source_bytes=source)
    else:
        raise IRValidationError("unrecognized frontend format")
    return result


def verification_timeout(baseline_s: float | None, *, floor_s: float = 300) -> float:
    """Derive a wall watchdog from the previous build/extraction, never a proof budget."""
    if isinstance(floor_s, bool) or not math.isfinite(floor_s) or floor_s <= 0:
        raise ValueError("invalid wall timeout")
    if baseline_s is None:
        return max(floor_s, 900)
    if isinstance(baseline_s, bool) or baseline_s < 0 or not math.isfinite(2 * baseline_s):
        raise ValueError("invalid baseline duration")
    return max(floor_s, 60 + 2 * math.ceil(baseline_s))


def stage_candidate(directory: Path, candidate: bytes, *, root: Path, relative: Path) -> Path:
    """Create the candidate in a private view of an immutable source tree.

    Use inside the guarded launcher's existing TemporaryDirectory. Preserve
    the relative filename and sibling data at every ancestor, without copying
    the project, following symlinks for writes or modifying the source.
    """
    candidate.decode("utf-8")
    if relative.is_absolute() or not relative.parts or ".." in relative.parts:
        raise ValueError("expected a path relative to the project root")
    root = root.absolute()
    if not (root / relative).is_file():
        raise ValueError("missing original source file")
    # mkdir(exist_ok=False) and exclusive create prevent stale or redirected
    # candidates. Keep the whole view inside the caller's private directory.
    view = directory / "project"
    view.mkdir()
    base = root
    for part in relative.parts:
        for sibling in base.iterdir():
            if sibling.name != part and not directory.absolute().is_relative_to(sibling):
                (view / sibling.name).symlink_to(sibling)
        base = base / part
        view = view / part
        if base != root / relative:
            view.mkdir()
    with view.open("xb") as stream:
        stream.write(candidate)
    return view


class ModuleGuard:
    """Share a fresh positive original check within ONE immutable module invocation.

    The caller owns the frozen compiler, setup, imports and data for this call.
    Instantiate per invocation. No receipt is persisted or accepted from disk.
    Feed the normal original-source check and cli.adapt_source through the
    same guard. A cold guard always calls the verifier, including for no edits.
    """

    def __init__(self, original: bytes, verify: Verify):
        self._original = original
        self._verify = verify
        self._passed = False
        self.calls = 0
        self.reuses = 0

    def __call__(self, candidate: bytes) -> Verdict:
        if self._passed and candidate == self._original:
            self.reuses += 1
            return True, [], 0.0
        self.calls += 1
        passed, errors, elapsed = self._verify(candidate)
        if candidate == self._original and passed is True and not errors:
            self._passed = True
        return passed, errors, elapsed


# Command.elabCommandTopLevel can report errors in nested snapshot tasks.
# The stock Shell uses the snapshot tree. Frontend.processCommand's caller
# must do this explicitly, including for the DAG's nested command replays.
_JOIN_SNAPSHOTS = b"""
private def collectCommandDiagnostics (st : Command.State) : Command.State := Id.run do
  let mut messages := st.messages
  for task in st.snapshotTasks do
    for snap in task.get.getAll do
      messages := messages ++ snap.diagnostics.msgLog
  return { st with messages, snapshotTasks := #[] }
"""


def compiler_elaboration_driver(tool: bytes) -> bytes:
    """Use the shell's default elaboration mode, respecting explicit setup options.

    Apply to both extractors when recovering a failed synchronous frontend.
    Run the ordinary whole-module guard on its result, as on the primary path.
    """
    header = b"open Lean Elab Command Frontend Meta PrettyPrinter"
    opts = b"opts := Lean.Elab.async.set opts false"
    state = b"let stAfter := fAfter.commandState"
    if any(tool.count(anchor) != 1 for anchor in (header, opts, state)):
        raise ValueError("unrecognized extractor command loop")
    tool = tool.replace(header, header + b"\n" + _JOIN_SNAPSHOTS)
    tool = tool.replace(opts, b"opts := Lean.Elab.async.setIfNotSet opts true")
    tool = tool.replace(
        state,
        b"let stAfter := collectCommandDiagnostics fAfter.commandState\n"
        b"      Frontend.setCommandState stAfter",
    )
    if b"verifyCommandReplay" in tool:
        replay = b"| .ok (_, stReplay) =>"
        if tool.count(replay) != 1:
            raise ValueError("unrecognized DAG command replay")
        tool = tool.replace(
            replay,
            b"| .ok (_, replayState) =>\n"
            b"      let stReplay := collectCommandDiagnostics replayState",
        )
    return tool


_RULE_FORMAT = "pl-explicit-rules/1"
_RUNTIME_FORMAT = "pl-explicit-runtime/1"


def _digest(obj: Json) -> str:
    return sha256_bytes(canonical_json_dumps(obj).encode("utf-8"))


def split_explicit_ir(payload: Json, source: bytes) -> tuple[Json, Json]:
    """Publish deterministic rule IR and a lossless per-run telemetry sidecar.

    Validate before projecting. Keep *all* v2 routing predicates, including
    dag-fallback's positive ratio test. A change in a decision still fails
    strict comparison. A distinct schema prevents old readers from silently
    substituting zeros for absent counters.
    """
    checked = validate_explicit_ir(payload, source_bytes=source)
    declarations = []
    samples = []
    for raw in payload["declarations"]:  # preserve order, even for unsorted input
        decl = checked.by_name[raw["name"]]
        item = raw.copy()
        if "heartbeat_rules" in item:
            raise IRValidationError("reserved heartbeat_rules field")
        sample: Json = {"name": decl.name}
        rules = []
        if "hb_used" in item:
            sample["hb_used"] = item.pop("hb_used")
            if decl.hb_ratio > 0:
                rules.append("hb_ratio>0")
            if decl.hb_ratio >= 0.04:
                rules.append("hb_ratio>=0.04")
            if decl.hb_used >= 12000:
                rules.append("hb_used>=12000")
        if item.get("tactic_steps"):
            steps = []
            deltas = []
            for index, old in enumerate(item["tactic_steps"]):
                step = old.copy()
                delta = step.pop("hb_delta", None)
                deltas.append(delta)
                if decl.hb_max and delta is not None and float(delta) / decl.hb_max >= 0.04:
                    rules.append(f"tactic_steps[{index}].hb_ratio>=0.04")
                steps.append(step)
            item["tactic_steps"] = steps
            sample["hb_deltas"] = deltas
        item["heartbeat_rules"] = rules
        declarations.append(item)
        samples.append(sample)
    stable = dict(payload, format=_RULE_FORMAT, declarations=declarations)
    runtime = {
        "format": _RUNTIME_FORMAT,
        "source_sha256": checked.source_sha256,
        "rule_ir_sha256": _digest(stable),
        "original_ir_sha256": _digest(payload),
        "declarations": samples,
    }
    return stable, runtime


def restore_explicit_ir(stable: Json, runtime: Json, source: bytes) -> Json:
    """Reassemble validated v1 data for consumers needing the original numbers."""
    if (
        not isinstance(stable, dict)
        or not isinstance(runtime, dict)
        or stable.get("format") != _RULE_FORMAT
        or runtime.get("format") != _RUNTIME_FORMAT
        or runtime.get("source_sha256") != sha256_bytes(source)
        or runtime.get("rule_ir_sha256") != _digest(stable)
    ):
        raise IRValidationError("wrong source or ExplicitIR telemetry binding")
    samples = runtime.get("declarations")
    if (
        not isinstance(samples, list)
        or not isinstance(stable.get("declarations"), list)
        or len(samples) != len(stable["declarations"])
    ):
        raise IRValidationError("missing telemetry records")
    declarations = []
    for rule, sample in zip(stable["declarations"], samples, strict=True):
        if not isinstance(sample, dict) or sample.get("name") != rule["name"]:
            raise IRValidationError("mismatched telemetry declaration")
        item = rule.copy()
        item.pop("heartbeat_rules", None)
        if "hb_used" in sample:
            item["hb_used"] = sample["hb_used"]
        if item.get("tactic_steps"):
            deltas = sample.get("hb_deltas")
            if not isinstance(deltas, list) or len(deltas) != len(item["tactic_steps"]):
                raise IRValidationError("missing tactic telemetry")
            item["tactic_steps"] = [
                step if delta is None else dict(step, hb_delta=delta)
                for step, delta in zip(item["tactic_steps"], deltas, strict=True)
            ]
        declarations.append(item)
    restored = dict(stable, format=EXPLICIT_IR_FORMAT, declarations=declarations)
    if split_explicit_ir(restored, source) != (stable, runtime):
        raise IRValidationError("changed telemetry or rule decisions")
    return restored


def transient_proof_refs(declaration: Json) -> list[str]:
    """Detect references to elaborator-generated proof names in a DAG proposal.

    Replay against the original prefix cannot certify that a previous edit
    still creates a helper with the same index. Reject that candidate as a
    unit. Never remove individual splices from a jointly replayed set.
    """
    from .ir import tokenize_lean

    rendered = [declaration.get("rendered_proof"), declaration.get("root_pp")]
    rendered.extend(s.get("rendered_replacement") for s in declaration.get("subproofs", []))
    return sorted(
        {
            token.text
            for text in rendered
            if isinstance(text, str) and "_proof_" in text
            for token in tokenize_lean(text)
            if token.kind == "ident"
            and re.fullmatch(r"_proof_[0-9]+", token.text.rsplit(".", 1)[-1].strip("«»"))
        }
    )


def dag_candidates(payload: Json, source: bytes) -> tuple[Json, dict[str, list[str]]]:
    """Return an adaptation-only view and diagnostics. Export the full DAG unchanged."""
    validated = validate_dag_ir(payload, source_bytes=source)
    rejected = {
        decl.name: refs
        for decl in validated.declarations
        if (refs := transient_proof_refs(decl.raw))
    }
    if not rejected:
        return payload, {}
    key = "declarations" if "declarations" in payload else "theorems"
    entries = payload[key]
    if isinstance(entries, dict):
        kept = {k: d for k, d in entries.items() if d.get("name", k) not in rejected}
    else:
        kept = [d for d in entries if d["name"] not in rejected]
    return {**payload, key: kept}, rejected
