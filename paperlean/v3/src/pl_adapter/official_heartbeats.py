"""PaperLean-only empirical screening and local adaptation receipts.

Native intervals are in raw allocation units. They route modules to the
existing proof pipeline and never authorize an edit or an acceptance verdict.
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import tempfile
from typing import Any, Callable, Mapping

from pl_adapter import cli
from pl_adapter.ir import sha256_bytes, tokenize_lean

DEFAULT_THRESHOLD_PERMILLE = 250
DEFAULT_MAX_HEARTBEATS_RAW = 200_000_000
CACHE_FORMAT = "pl-adaptation/9"
ROOT = Path(__file__).resolve().parents[2]
Json = dict[str, Any]


def threshold_permille(value: int | None = None) -> int:
    if value is None:
        text = os.getenv("PAPERLEAN_HEARTBEAT_THRESHOLD_PERMILLE", "")
        return int(text) if re.fullmatch("[0-9]+", text) else DEFAULT_THRESHOLD_PERMILLE
    if type(value) is not int or value < 0:
        raise ValueError("Expected a nonnegative heartbeat threshold in permille")
    return value


def _trace_hash(trace: Any) -> str:
    """Lake.BuildMetadata, including legacy decimal objects and numeric stubs."""
    raw = trace
    if isinstance(trace, dict):
        raw = trace["depHash"]
        if (type(trace.get("synthetic", False)) is not bool
                or not isinstance(trace.get("inputs", []), list)
                or not isinstance(trace.get("log", []), list)):
            raise ValueError("Invalid trace metadata")
        if "schemaVersion" not in trace:
            if not isinstance(raw, str) or not re.fullmatch("[0-9]+", raw):
                raise ValueError("Invalid legacy trace")
            raw = int(raw)
        elif isinstance(raw, str) and re.fullmatch("[0-9a-fA-F]{16}", raw):
            return raw.lower()
    if type(raw) is int and 0 <= raw < 1 << 64:
        return f"{raw:016x}"
    raise ValueError("Invalid Lake trace hash")


def read_record(path: Path, module: str, key: str) -> Json | None:
    """Only accept the requested format-1 module and trace, never a verdict."""
    try:
        return validated_record(json.loads(path.read_bytes()), module, key)
    except (OSError, ValueError, TypeError, RecursionError):
        return None


def validated_record(record: Json, module: str, key: str | None = None) -> Json | None:
    """Copy and validate advisory intervals supplied by a build or a cache."""
    try:
        if (type(record["format"]) is not int or record["format"] != 1
                or record["module"] != module or not isinstance(record["traceHash"], str)
                or not record["traceHash"] or (key is not None and record["traceHash"] != key)
                or any(not isinstance(record.get(k, ""), str)
                       for k in ("paperlean", "build", "githash"))
                or not isinstance(record["decls"], list)):
            return None
        decls = []
        for row in record["decls"]:
            if not isinstance(row, dict) or not isinstance(row["name"], str):
                return None
            d = row.copy()
            for field in ("col", "endLine", "endCol"):
                d.setdefault(field, 0)
            for field in ("line", "col", "endLine", "endCol", "start", "end", "used", "max"):
                if type(d[field]) is not int or d[field] < 0:
                    return None
            if d["used"] != max(0, d["end"] - d["start"]):
                return None
            decls.append(d)
        return {**record, "decls": decls}
    except (OSError, ValueError, TypeError, KeyError, RecursionError):
        return None


def lake_record(workspace: Path, module: str, source: Path, expected: bytes) -> Json | None:
    """A build tree may be separate from the immutable project snapshot."""
    if not all(part and "/" not in part for part in module.split(".")):
        return None
    base = workspace / ".lake"
    stem = Path(*module.split("."))
    trace = (base / "build/lib/lean" / stem).with_suffix(".trace")
    try:
        stamp = trace.stat().st_mtime_ns
        if source.stat().st_mtime_ns > stamp:
            return None
        for suffix in (".setup.json", ".setup.paperlean"):
            setup = (base / "build/ir" / stem).with_suffix(suffix)
            if setup.is_file() and setup.stat().st_mtime_ns > stamp:
                return None
        if source.read_bytes() != expected:
            return None
        key = _trace_hash(json.loads(trace.read_bytes()))
        return read_record(base / "paperlean-heartbeats.paperlean" / f"{module}-{key}.json",
                           module, key)
    except (OSError, ValueError, TypeError, KeyError, RecursionError):
        return None


def deduplicate_decls(decls: list[Json]) -> list[Json]:
    """Coalesce async intervals without summing overlapping measurements."""
    seen = {}
    for d in decls:
        name = d["name"]
        key = (name,) if name and not name.startswith("<") else (name, d["line"], d["col"])
        if key not in seen:
            seen[key] = d.copy()
            continue
        old = seen[key]
        old["start"] = min(old["start"], d["start"])
        old["end"] = max(old["end"], d["end"])
        old["used"] = max(old["used"], d["used"])
        old["max"] = min(filter(bool, (old["max"], d["max"])), default=0)
        for a, b, merge in (("line", "col", min), ("endLine", "endCol", max)):
            if not old[a]:
                old[a], old[b] = d[a], d[b]
            elif d[a]:
                old[a], old[b] = merge((old[a], old[b]), (d[a], d[b]))
    return list(seen.values())


def flag_reason(decl: Json, threshold: int = DEFAULT_THRESHOLD_PERMILLE) -> str | None:
    if threshold == 0:
        return "exact"
    limit = decl["max"]
    if limit == 0:
        return None
    if decl["used"] * 1000 >= limit * threshold:
        return "threshold"
    if limit < DEFAULT_MAX_HEARTBEATS_RAW:
        return "lowered_max_heartbeats"
    return None


def structural_signals(source: str) -> list[str]:
    """Conservative module-level signals. Synthesis may be entirely implicit."""
    words = [t.text.rsplit(".", 1)[-1].rstrip("!") for t in tokenize_lean(source)
             if t.kind in {"ident", "punct"}]
    tokens = set(words)
    reasons = set()
    if tokens & {"let", "letI", "haveI", "inferInstance", "inferInstanceAs"}:
        reasons.add("local_or_synthesized_instance")
    if "_" in tokens:
        reasons.add("placeholder")
    if "by" in tokens:
        heavy = cli._HEAVY_ELAB_TACTICS | {"grind", "simp_all", "linear_combination", "tauto",
                                          "bv_decide", "norm_cast", "simp", "exact?", "apply?"}
        if (tokens & heavy or any(w.rstrip("?") in heavy for w in tokens)
                or sum(w in cli._SIMP_FAMILY_TACTICS for w in words) >= 2):
            reasons.add("heavy_tactic")
        if tokens & {"have", "suffices", "obtain", "intro", "intros", "rintro", "rcases",
                     "cases", "fun", "λ", "induction", "match", "rename_i", "generalize",
                     "set", "choose"}:
            reasons.add("proof_binder")
    if tokens & {"by", "fun", "λ", "∀"}:
        # Type heads can be qualified, parenthesized, or used by section variables.
        # Include aliases and uses inside composite types, not just a direct colon.
        local = {w for prev, w in zip(words, words[1:]) if prev in {"def", "abbrev"}}
        if local and any(w in local and prev not in {"def", "abbrev"}
                         for prev, w in zip(words, words[1:])):
            reasons.add("local_type_head")
    return sorted(reasons)


def screen(source: str, record: Json | None, threshold: int = DEFAULT_THRESHOLD_PERMILLE,
           *, origin: str = "lake") -> Json:
    threshold_permille(threshold)
    signals = structural_signals(source)
    result = dict(status="unknown", threshold_permille=threshold, structural_signals=signals,
                  origin="missing", flagged_decls=[], recorded_decls=None)
    if record is None:
        return result
    flags = []
    for d in deduplicate_decls(record["decls"]):
        reason = flag_reason(d, threshold)
        if reason:
            flags.append({k: d[k] for k in ("name", "line", "col", "endLine", "endCol",
                                           "used", "max")} | {"reason": reason})
    result.update(origin=origin, traceHash=record["traceHash"], recorded_decls=len(record["decls"]),
                  flagged_decls=flags, status="flagged" if flags or signals or threshold == 0
                  else "below_threshold")
    return result


def verdict(row: Json) -> tuple[str, str]:
    """Only the independent acceptance harness can issue an official verdict."""
    boundary = "unverified_or_boundary"
    if row["failed"]:
        return "unknown", boundary
    if row["uncovered_or_boundary_items"]:
        return "partial_with_uncovered_risks", boundary
    if row["analysis"] == "native_heartbeats" and not row["changed"]:
        return "below_threshold", "estimated"
    if row["changed"] and row["paperlean_verify"].get("verify_passed") is True:
        return "adapted_paperlean_rechecked", "paperlean_internal"
    return "unknown", boundary


def _digest(value: Any) -> str:
    return sha256_bytes(json.dumps(value, sort_keys=True, separators=(",", ":"),
                                   allow_nan=False).encode())


@dataclass(frozen=True)
class Invocation:
    module: str
    source: Path
    setup: Path
    cwd: Path
    scratch: Path
    binary: Path
    environment: Mapping[str, str]
    lean_args: tuple[str, ...]
    weak_lean_args: tuple[str, ...]
    policy: Json
    resolve_imports: Callable[[], Json]
    observed: tuple[Path, ...] = ()


@dataclass(frozen=True)
class Snapshot:
    fingerprints: dict[str, str]
    versions: str

    @property
    def key(self) -> str:
        return _digest([CACHE_FORMAT, self.fingerprints])


def _metadata(info: os.stat_result) -> tuple[int, ...]:
    return (info.st_dev, info.st_ino, info.st_mode, info.st_size,
            info.st_mtime_ns, info.st_ctime_ns)


def _version(path: Path) -> tuple[Any, ...]:
    info = path.stat()
    if not stat.S_ISREG(info.st_mode):
        raise ValueError("Non-regular input")
    return (_metadata(info), _metadata(path.lstat()), str(path.resolve(strict=True)))


class _Observation:
    """Track content and identity, including link changes and same-size rewrites."""

    def __init__(self, invocation: Invocation, memo: dict):
        self.invocation = invocation
        self.memo = memo
        self.versions = {}

    def logical(self, path: Path) -> str:
        scratch = self.invocation.scratch
        if path.is_relative_to(scratch):
            return "<scratch>/" + str(path.relative_to(scratch))
        return str(path)

    def file(self, path: Path) -> tuple[str, str]:
        path = self.invocation.cwd / path
        before = _version(path)
        name = self.logical(path)
        if self.versions.setdefault(path, before) != before:
            raise ValueError("Input changed between observations")
        # Only share bytes within one traversal, indexed by live file identity.
        digest = self.memo.get(before)
        if digest is None:
            with path.open("rb") as stream:
                if _metadata(os.fstat(stream.fileno())) != before[0]:
                    raise ValueError("Input replaced before read")
                digest = hashlib.file_digest(stream, "sha256").hexdigest()
                if _metadata(os.fstat(stream.fileno())) != before[0] or _version(path) != before:
                    raise ValueError("Input changed during read")
            self.memo[before] = digest
        return name, digest

    def finish(self) -> str:
        for path, before in self.versions.items():
            if _version(path) != before:
                raise ValueError("Input changed during observation")
        return _digest(sorted((str(p), v) for p, v in self.versions.items()))

    def external_versions(self) -> str:
        """Recreated scratch objects bind by content. Retain external link and stat identity."""
        durable = []
        for path, version in self.versions.items():
            if not path.is_relative_to(self.invocation.scratch):
                durable.append((str(path), version))
            elif not Path(version[2]).is_relative_to(self.invocation.scratch):
                durable.append((self.logical(path), (version[0], version[2])))
        return _digest(sorted(durable))


def _adapter_digest(obs: _Observation) -> str:
    paths = [ROOT / "spec/compiler_diff_catalog.json"]
    for folder, ext in (("src/pl_adapter", "*.py"), ("lean_extractor", "*.lean")):
        files = sorted((ROOT / folder).rglob(ext))
        if not files:
            raise ValueError("Missing adapter sources")
        paths.extend(files)
    return _digest([(str(p.relative_to(ROOT)), obs.file(p)[1]) for p in paths])


def _closure_digest(obs: _Observation, graph: Json) -> str:
    """Follow the actual parsed header and compiled edges, including the sysroot."""
    modules = graph["modules"]
    roots = graph["imports"]
    if not isinstance(modules, dict) or not isinstance(roots, list):
        raise ValueError("Missing import graph")
    if not set(obs.invocation.policy.get("imports", ())).issubset(roots):
        raise ValueError("Unresolved source import")
    for imp in graph["setup"].get("imports") or []:
        if imp["module"] not in roots:
            raise ValueError("Missing setup import")
    pending = list(roots)
    seen = {}
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        node = modules[name]  # Missing direct or transitive edges fail closed.
        files, imports = node["files"], node["imports"]
        if (not isinstance(imports, list) or not isinstance(files, list) or not files
                or not files[0].endswith(".olean")):
            raise ValueError("Incomplete import artifacts")
        seen[name] = (imports, [obs.file(Path(p)) for p in files])
        pending.extend(imports)
    if seen.keys() != modules.keys():
        raise ValueError("Disconnected import graph")
    return _digest([roots, seen])


def _observe(inv: Invocation, memo: dict) -> Snapshot:
    obs = _Observation(inv, memo)
    src, source_hash = obs.file(inv.source)
    setup_file = obs.file(inv.setup)
    compiler = [obs.file(inv.binary.parent.parent / rel) for rel in cli._PAPERLEAN_RELEASE]
    env = dict(inv.environment)
    if not env:
        raise ValueError("Missing effective environment")
    if "LEAN_PATH" in env:
        env["LEAN_PATH"] = os.pathsep.join(obs.logical(Path(p)) if p else ""
                                           for p in env["LEAN_PATH"].split(os.pathsep))
    extras = [obs.file(p) for p in inv.observed]
    for name in ("LEAN_OLEAN_PACK", "LEAN_IMPORT_IMAGE", "PAPERLEAN_NATIVE_LIBS"):
        extras.extend(obs.file(Path(p)) for p in env.get(name, "").split(os.pathsep) if p)
    code = _adapter_digest(obs)
    graph = inv.resolve_imports()
    setup = graph["setup"]
    if setup["name"] != inv.module:
        raise ValueError("Wrong module setup")
    # Bind all expanded artifacts, even if an override made one unreachable.
    for parts in setup["importArts"].values():
        for part in parts:
            extras.extend(obs.file(Path(p)) for p in part)
    for plugin in setup["plugins"]:
        extras.append(obs.file(Path(plugin["path"] if isinstance(plugin, dict) else plugin)))
    extras.extend(obs.file(Path(p)) for p in setup["dynlibs"])
    fingerprints = dict(
        adapter_code_digest=code, paperlean_compiler_id=_digest(compiler),
        environment_digest=_digest(env), source_sha256=source_hash,
        module_setup_digest=_digest([setup_file, setup]),
        lean_args_digest=_digest(dict(leanArgs=inv.lean_args, weakLeanArgs=inv.weak_lean_args)),
        import_closure_digest=_closure_digest(obs, graph), observed_inputs_digest=_digest(extras),
        external_metadata_digest=obs.external_versions(),
        policy_digest=_digest([inv.module, src, str(inv.cwd), inv.policy]),
    )
    return Snapshot(fingerprints, obs.finish())


_CACHE_ERRORS = (OSError, ValueError, KeyError, IndexError, AttributeError, TypeError,
                 RuntimeError, OverflowError, RecursionError)


class AdaptationCache:
    """Content-addressed, local receipts, separate from Lake's acceptance files."""

    def __init__(self, directory: Path):
        self.directory = directory
        self._hashes = {}

    def snapshot(self, invocation: Invocation) -> Snapshot | None:
        try:
            return _observe(invocation, self._hashes)
        except _CACHE_ERRORS:
            return None

    def _path(self, snapshot: Snapshot) -> Path:
        return self.directory / (snapshot.key + ".json")

    def read(self, invocation: Invocation, before: Snapshot | None) -> Json | None:
        if before is None:
            return None
        try:
            receipt = json.loads(self._path(before).read_bytes())
            result = receipt["result"]
            if (receipt["format"] != CACHE_FORMAT or receipt["inputs"] != before.fingerprints
                    or receipt["checksum"] != _digest([before.key, result])
                    or not isinstance(result, dict) or self.snapshot(invocation) != before):
                return None
            return result
        except _CACHE_ERRORS:
            return None

    def publish(self, invocation: Invocation, before: Snapshot | None, result: Json) -> bool:
        if before is None:
            return False
        try:
            self.directory.mkdir(parents=True, exist_ok=True)
            receipt = dict(format=CACHE_FORMAT, inputs=before.fingerprints, result=result,
                           checksum=_digest([before.key, result]))
            with tempfile.NamedTemporaryFile(dir=self.directory, delete=False) as stream:
                tmp = Path(stream.name)
                try:
                    stream.write(json.dumps(receipt, sort_keys=True, allow_nan=False).encode())
                    stream.close()
                    if self.snapshot(invocation) != before:
                        return False
                    tmp.replace(self._path(before))
                    return True
                finally:
                    tmp.unlink(missing_ok=True)
        except _CACHE_ERRORS:
            return False


def official_diagnostics(workspace: Path, record: Json | None,
                         report_path: Path | None = None) -> list[Json]:
    """Use Lake's exact or empirical diagnostics as location hints only.

    Both the cached verdict and the aggregate report are advisory. A changed
    source or setup invalidates lake_record, so stale reports cannot route it.
    No pass/fail label from these files is a Stock receipt.
    """
    if not record:
        return []
    directory = workspace / ".lake/paperlean-heartbeats.paperlean"
    module, key = record["module"], record["traceHash"]
    files = [report_path] if report_path else [
        directory / f"{module}-{key}.verdict.json", directory / "official-heartbeats.json"]
    for path in files:
        try:
            doc = json.loads(path.read_bytes())
            rows = doc.get("modules", [doc])
            for row in rows:
                if row.get("module") != module or row.get("traceHash") != key:
                    continue
                errors = [
                    {"pos": {"line": d["posLine"], "column": d.get("posCol", 0)}}
                    for d in row.get("officialDiagnostics", row.get("diagnostics", []))
                    if d.get("severity") == "error" and d.get("isHeartbeatTimeout") is True
                ]
                if errors:
                    return errors
        except (OSError, ValueError, TypeError, KeyError, AttributeError, RecursionError):
            continue
    return []


def declaration_sites(source: bytes, explicit: Json, errors: list[Json]) -> list[str]:
    """Translate compiler character positions to the extractor's raw UTF-8 spans."""
    lines, offsets = cli._build_line_byte_offsets(source.decode())
    found = set()
    for error in errors:
        pos = error.get("pos")
        if not isinstance(pos, dict) or type(pos.get("line")) is not int:
            continue
        line, column = pos["line"], pos.get("column", 0)
        if (not 1 <= line <= len(lines) or type(column) is not int
                or not 0 <= column <= len(lines[line - 1])):
            continue
        byte = cli._diag_pos_to_byte_offset(lines, offsets, len(source), pos)
        sites = []
        for decl in explicit["declarations"]:
            if not decl.get("proof_span"):
                continue
            start, end = decl.get("decl_span") or decl["proof_span"]
            if start <= byte < end:
                sites.append((end - start, decl["name"]))
        if sites:
            found.add(min(sites)[1])
    return sorted(found)
