"""Serial batch frontend and Stock-first, declaration-selective adaptation.

Use one worker per immutable compiler/search environment. The independent Stock
verifier owns its own metadata-only frontend and never loads a PaperLean driver.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass, field
import hmac
import json
import math
import os
from pathlib import Path
import subprocess
import tempfile
import threading
from time import monotonic
from typing import Any, Iterable

from . import cli, official_heartbeats as hb
from .ir import (DAG_IR_FORMAT, EXPLICIT_IR_FORMAT, sha256_bytes, validate_dag_ir,
                 validate_explicit_ir, verify_adaptation_invariants)
from .receipt_trust import ImportIndex, StockVerifier, canonical, compiler_args, digest

LEAN = Path(__file__).resolve().parents[2] / "lean_extractor"
Json = dict[str, Any]


def _diagnostic_sites(data: bytes, explicit: Json, errors: list[Json],
                      metrics: Json | None = None) -> tuple[list[str], frozenset[str]]:
    """Localize Stock errors on the bytes it saw, including after tier 1.

    Proofs can change byte and line counts. Rebase declaration spans with
    the accepted tier-1 splice lengths, never with estimated heartbeat costs.
    """
    if metrics:
        changes = [(d["proof_span"][1], d["adapted_proof_bytes"] - d["orig_proof_bytes"])
                   for d in metrics["per_declaration"] if d["chosen_pass"] != "unchanged"]

        def relocate(span):
            return [i + sum(delta for end, delta in changes if end <= i) for i in span]

        explicit = dict(declarations=[
            dict(d, decl_span=relocate(d.get("decl_span") or d["proof_span"]))
            for d in explicit["declarations"] if d.get("proof_span")])
    primary = [e for e in errors if "timeout" in e.get("data", "")
               and "maximum number of heartbeats" in e.get("data", "")]
    timed_out = frozenset(hb.declaration_sites(data, explicit, primary))
    return sorted(timed_out) or hb.declaration_sites(data, explicit, errors), timed_out


class BatchFrontend:
    """One serialized JSONL session. Keep the context open across modules."""

    def __init__(self, binary: Path, cwd: Path, scratch: Path, environment: dict[str, str],
                 *, metadata_only: bool = False, timeout: float = 900,
                 verifier: StockVerifier | None = None):
        if not math.isfinite(timeout) or timeout <= 0:
            raise ValueError("invalid frontend timeout")
        self.binary = binary.resolve(strict=True)
        self.cwd, self.scratch = cwd.resolve(strict=True), scratch.resolve(strict=True)
        self.metadata_only, self.timeout = metadata_only, timeout
        self.environment = environment.copy()
        root = self.binary.parent.parent
        self._verifier = verifier
        if any(c in str(root) for c in (":", ";", "$")):
            raise ValueError("invalid compiler runtime path")
        if metadata_only:
            self._check_metadata_owner()
        else:
            self.environment = {k: v for k, v in self.environment.items()
                                if not k.startswith(("LD_", "PAPERLEAN_HEARTBEATS_", "PL_ADAPTER_"))}
            self.environment.update(LEAN_SYSROOT=str(root), LD_LIBRARY_PATH=str(root / "lib/lean"),
                                    PATH=str(root / "bin") + os.pathsep + os.defpath)
        paths = [self.cwd / p for p in self.environment.get("LEAN_PATH", "").split(os.pathsep) if p]
        self.index = ImportIndex(self.cwd, [*paths, root / "lib/lean"], self.request)
        self.starts = self.extract_calls = self.dag_calls = self.import_hits = 0
        self._process = self._stderr = None
        self._loaded = {}
        self._native = self._last = None
        self._input = None
        self.objects: dict[str, Path] = {}
        self.extract_seconds = None

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.close()

    def close(self):
        if self._process is not None:
            p = self._process
            self._process = None
            try:
                p.stdin.close()
                p.wait(timeout=3)
            except (OSError, subprocess.TimeoutExpired):
                p.kill()
                p.wait()
            p.stdout.close()
        if self._stderr:
            self._stderr.close()
        self._loaded.clear()
        self._native = self._last = self._input = None

    def _check_metadata_owner(self):
        owner = self._verifier
        if (type(owner) is not StockVerifier or self.binary != owner.binary
                or self.environment != owner.env or self.cwd != owner.cwd or self.scratch != owner.scratch):
            raise ValueError("metadata worker requires the owning Stock verifier")
        owner._validate_binary()

    def _start(self):
        if self.metadata_only:
            self._check_metadata_owner()
        else:
            cli._validate_paperlean_binary(self.binary)
        self._stderr = tempfile.TemporaryFile(dir=self.scratch)
        # The Stock-only helper is linked against Stock. It can read import
        # metadata but contains neither extraction nor acceptance logic.
        driver = (LEAN.parent / "extractors/pl-stock-metadata" if self.metadata_only else
                  self.binary.with_name("pl-batch-worker"))
        env = self.environment.copy()
        # Resolve the driver itself only from the guarded sysroot.
        env["PL_BATCH_PATH"] = env.pop("LEAN_PATH", "")
        self._process = subprocess.Popen([driver], env=env, cwd=self.cwd,
                                         stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=self._stderr)
        self.starts += 1

    def request(self, op: str, **kwargs):
        if self.metadata_only and op not in ("header", "edges"):
            raise ValueError("metadata-only worker")
        if self._process is None:
            self._start()
        p = self._process
        timer = threading.Timer(self.timeout, p.kill)
        timer.start()
        try:
            p.stdin.write(canonical(dict(op=op, **kwargs)) + b"\n")
            p.stdin.flush()
            logs = bytearray()
            while line := p.stdout.readline():
                if line.startswith(b"PL_BATCH "):
                    reply = json.loads(line[9:])
                    if "error" in reply:
                        raise RuntimeError(f"frontend {op}: {reply['error']}")
                    return reply["result"]
                logs += line
                del logs[:-4096]
            self._stderr.seek(max(0, self._stderr.tell() - 4096))
            logs += self._stderr.read()
            raise RuntimeError(f"frontend {op} terminated or timed out: {logs.decode(errors='replace')}")
        except (ValueError, KeyError, RuntimeError, OSError):
            self.close()
            raise
        finally:
            timer.cancel()

    @staticmethod
    def _ir(fmt, data, rows, **fields):
        payload = dict(format=fmt, source_sha256=sha256_bytes(data), declarations=rows, **fields)
        if b"\r\n" in data:
            from .edge_fixes_v3 import source_coordinates
            return source_coordinates(dict(payload, byte_coordinates="lean-crlfToLf-utf8/1"), data)
        validate = validate_explicit_ir if fmt == EXPLICIT_IR_FORMAT else validate_dag_ir
        validate(payload, source_bytes=data)
        return payload

    def extract(self, source: Path, setup: Path, data: bytes, *,
                heartbeat_decls: Iterable[str] = ()) -> Json:
        source, setup = self.cwd / source, self.cwd / setup
        before = self.index.snapshot(source, data, setup)
        if ((self._native is not None and before.native != self._native)
                or any(k in self._loaded and self._loaded[k] != v for k, v in before.modules.items())):
            # Global initializer state cannot mix two versions of one module.
            self.close()
        self._last = None
        self._loaded.update(before.modules)
        self._native = before.native
        token = digest([str(source), sha256_bytes(data), before.setup_digest, before.closure_digest])
        self.extract_calls += 1
        started = monotonic()
        result = self.request("extract", token=token, file=str(source), setup=str(setup),
                              text=data.decode(), generation=before.closure_digest,
                              heartbeatDecls=sorted(set(heartbeat_decls)))
        self.extract_seconds = monotonic() - started
        self.import_hits += int(result["importHit"])
        if not result["ok"]:
            raise RuntimeError(f"PaperLean extraction failed: {result['diagnostics'][:3]}")
        if self.index.snapshot(source, data, setup) != before:
            self.close()
            raise RuntimeError("extraction inputs changed")
        explicit = self._ir(EXPLICIT_IR_FORMAT, data, result["declarations"],
                            diagnostics=result["diagnostics"])
        self._last = (token, data)
        self._input = source, setup, before
        return explicit

    def check_inputs(self):
        if self._input is not None:
            source, setup, before = self._input
            if self.index.snapshot(source, self._last[1], setup) != before:
                raise RuntimeError("PaperLean inputs changed during verification")

    def _token(self, data: bytes) -> str:
        if not self._last or self._last[1] != data:
            raise ValueError("no matching command snapshots")
        return self._last[0]

    def export_dag(self, data: bytes, decls: Iterable[str] = (), *,
                   force_export_dag: bool = False) -> Json:
        names = sorted(set(decls))
        if bool(names) == force_export_dag or not all(isinstance(n, str) and n for n in names):
            raise ValueError("expected --only-decls or --force-export-dag")
        token = self._token(data)
        self.dag_calls += 1
        if force_export_dag:
            return self._ir(DAG_IR_FORMAT, data, self.request("dag", token=token, decls=[], all=True))
        from .edge_fixes_v3 import source_coordinates
        source, setup, before = self._input
        if any("," in n or n.strip() != n for n in names):
            raise ValueError("unsupported name in declaration selection")
        with tempfile.TemporaryDirectory(dir=self.scratch) as work:
            out = Path(work) / "scoped.json"
            proc = subprocess.run([self.binary.with_name("pl-export-proof-dag"), setup, source, out,
                                   "--only-decls", ",".join(names)], cwd=self.cwd,
                                  env=self.environment, capture_output=True, timeout=self.timeout)
            if proc.returncode or b"PANIC at " in proc.stderr + proc.stdout:
                raise RuntimeError(f"scoped exporter failed: {proc.stderr[-1000:]!r}")
            result = source_coordinates(json.loads(out.read_bytes()), data)
        if sorted(d["name"] for d in result["declarations"]) != names:
            raise ValueError("selected DAG export coverage mismatch")
        if self.index.snapshot(source, data, setup) != before:
            raise RuntimeError("DAG inputs changed")
        return result

    def compile_object(self, source: Path, setup: Path, data: bytes, args: tuple[str, ...]):
        """Keep only successful full-file outputs for the declaration audit."""
        from .edge_fixes_v3 import verification_timeout
        cli._validate_paperlean_binary(self.binary)
        watchdog = min(self.timeout, verification_timeout(self.extract_seconds))
        path = Path(tempfile.mkdtemp(dir=self.scratch)) / "module.olean"
        proc = subprocess.run([self.binary, *compiler_args(args), "--setup", setup, "--json",
                               "-o", path, "--stdin", source], input=data, capture_output=True,
                              env=self.environment, cwd=self.cwd, timeout=watchdog)
        log = (proc.stdout + b"\n" + proc.stderr).decode()
        if proc.returncode < 0 or "PANIC at " in log:
            raise RuntimeError("PaperLean verifier failed")
        errors = cli._parse_paperlean_json_errors(log)
        if proc.returncode == 0 and not errors and path.is_file() and path.stat().st_size:
            self.objects[sha256_bytes(data)] = path
            return True, []
        if not errors:
            raise RuntimeError(f"inconclusive PaperLean verification: {log[-500:]}")
        return False, errors

    def recheck(self, original: bytes, candidate: bytes) -> Json:
        return self.request("recheck", token=self._token(original), text=candidate.decode())

    def verify_edit(self, source: Path, setup: Path, original: bytes, candidate: bytes,
                    args: tuple[str, ...]) -> tuple[bool, list[Json], float]:
        """Fast negative screen followed by a complete changed-file compiler gate."""
        if self.metadata_only:
            raise ValueError("metadata-only worker")
        args = compiler_args(args)
        source, setup = self.cwd / source, self.cwd / setup
        start = monotonic()
        if original == candidate:
            # The current extraction has already elaborated the entire original.
            # It may terminate the ladder but never establish Stock acceptance.
            self._token(original)
            return True, [], 0.0
        check = self.recheck(original, candidate)
        errors = [dict(pos=dict(line=m["line"], column=m["col"]), data=m["kind"])
                  for m in check["diagnostics"] if m["severity"] == "error"]
        if errors:
            return False, errors, monotonic() - start
        passed, errors = self.compile_object(source, setup, candidate, args)
        return passed, errors, monotonic() - start


def _local_rules(source: str, explicit: Json):
    """Preserve the ordinary conflict policy. Try small solved goals alone."""
    from .explicitizer import apply_explicitizer
    result, stats = apply_explicitizer(source, explicit)
    if source != result:
        return result, stats
    data = source.encode()
    validated = validate_explicit_ir(explicit, source_bytes=data)
    decl, = validated.declarations  # cli.adapt_source passes one command at a time
    span = decl.proof_span
    term = decl.raw.get("local_hb")
    if not (term and decl.is_by_tactic and span and len(term.encode()) <= 256):
        return result, stats
    proposed = data[:span.start] + term.encode() + data[span.end:]
    verify_adaptation_invariants(data, proposed, explicit_ir=validated)
    edit = dict(decl=decl.name, kind="replay_solved_goal", span=span.to_list(),
                site_spans=[span.to_list()], rule_id="RULE-HB-001", rule_ids=["RULE-HB-001"],
                status="applied", replacement=term)
    stats["candidate_sites"] += 1
    stats["transformed_sites"] += 1
    stats["candidates"].append(edit)
    stats["edits"].append(edit)
    return proposed.decode(), stats


def select_declarations(data: bytes, explicit: Json, flagged: Iterable[str] = ()) -> list[str]:
    """Only deep proof values with a cost or unresolved structural witness."""
    flags = set(flagged)
    selected = []
    for d in validate_explicit_ir(explicit, source_bytes=data).declarations:
        if d.proof_span is None or d.raw.get("needs_compression") is not True:
            continue
        features = cli._analyze_proof_syntax_features(d.proof_span.slice_bytes(data), d)
        if (d.name in flags or d.hb_ratio >= 0.04 or d.hb_used >= 12000
                or features["has_heavy_tactic"] or features["simp_count"] >= 2
                or d.non_whnf_fixed_binders or any(not h.safe for h in d.holes)
                or (d.is_by_tactic and features["has_local_let"])):
            selected.append(d.name)
    return selected


@dataclass(frozen=True)
class ModuleInput:
    name: str
    source: Path
    stock_setup: Path
    paper_setup: Path | None = None
    lean_args: tuple[str, ...] = ()
    weak_lean_args: tuple[str, ...] = ()
    observed: tuple[Path, ...] = ()
    nanoda: str = "unknown"  # independent outcome for these original bytes
    threshold: int = hb.DEFAULT_THRESHOLD_PERMILLE
    official_report: Path | None = None
    heartbeat_record: Json | None = None
    expected: bytes | None = None


@dataclass
class Result:
    output: bytes
    report: Json
    explicit_ir: Json | None = None
    dag_ir: Json | None = None


class RepairCache:
    """Cache proposals after a Stock rejection. Never infer a native verdict.

    The verifier key binds the candidate to the PaperLean check and all its
    witnesses. Every hit still goes through the independent Stock gate.
    """

    def __init__(self, directory: Path, key: bytes):
        self.directory, self.key = directory, key
        root = LEAN.parent
        code = [*sorted((root / "src/pl_adapter").glob("*.py")), *sorted(LEAN.glob("*.lean")),
                root / "spec/compiler_diff_catalog.json"]
        self.tool = digest([(p.name, sha256_bytes(p.read_bytes())) for p in code])

    def identity(self, frontend, source, setup, data, stock_key, screen, names):
        snap = frontend.index.snapshot(source, data, setup)
        # The ephemeral frontend driver and mirror roots are excluded.
        # Resolved module chains are already bound in the closure digest.
        return digest(["pl-verified-repair/1", self.tool, asdict(stock_key), str(frontend.binary),
                       str(frontend.cwd), snap.setup_digest, snap.closure_digest, screen, names])

    def _mac(self, raw):
        return hmac.digest(self.key, b"pl-verified-repair/1\0" + canonical(raw), "sha256").hex()

    def read(self, identity, data):
        try:
            obj = json.loads((self.directory / (identity + ".json")).read_bytes())
            payload = obj["payload"]
            if payload["identity"] != identity or not hmac.compare_digest(obj["signature"], self._mac(payload)):
                return None
            output = payload["output"].encode()
            explicit, dag = payload["explicit"], payload["dag"]
            checked = validate_explicit_ir(explicit, source_bytes=data)
            if dag is not None:
                validate_dag_ir(dag, source_bytes=data)
            verify_adaptation_invariants(data, output, explicit_ir=checked)
            report = payload["report"]
            if (report["output_sha256"] != sha256_bytes(output) or output == data or
                    report["metrics"]["paperlean_verify"]["verify_passed"] is not True):
                return None
            return Result(output, report, explicit, dag)
        except (OSError, TypeError, ValueError, AttributeError, KeyError, RecursionError):
            return None

    def publish(self, identity, result):
        report = {k: result.report[k] for k in ("metrics", "tier", "localized_decls", "rewrites",
                  "bytes_changed", "exported_decls") if k in result.report}
        report["output_sha256"] = sha256_bytes(result.output)
        payload = dict(identity=identity, report=report, output=result.output.decode(),
                       explicit=result.explicit_ir, dag=result.dag_ir)
        self.directory.mkdir(exist_ok=True, parents=True)
        with tempfile.NamedTemporaryFile(dir=self.directory, delete=False) as f:
            temp = Path(f.name)
            try:
                f.write(canonical(dict(payload=payload, signature=self._mac(payload))))
                f.close()
                temp.replace(self.directory / (identity + ".json"))
            finally:
                temp.unlink(missing_ok=True)


@dataclass
class Dataflow:
    stock: StockVerifier
    frontend: BatchFrontend
    nanoda_only_divergences: list[Json] = field(default_factory=list)
    cache: RepairCache | None = None

    def process(self, module: ModuleInput, *, decls: Iterable[str] = (),
                force_export_dag: bool = False) -> Result:
        """Never write the source. A failed row's bytes are for recovery only.

        Forced export is a read-only measurement with no acceptance verdict.
        It cannot replace or weaken the production Stock decision.
        """
        source = self.stock.cwd / module.source
        data = source.read_bytes()
        if module.expected is not None and data != module.expected:
            raise ValueError("source changed before dispatch")
        names = sorted(set(decls))
        if names and force_export_dag:
            raise ValueError("incompatible DAG modes")
        if module.nanoda not in ("unknown", "pass", "fail"):
            raise ValueError("expected a separate nanoda verdict")
        row = dict(module=module.name, mode="diagnostic" if force_export_dag else "production",
                   status="unknown", tier=None, changed=False, failed=True,
                   source_sha256=sha256_bytes(data), nanoda=module.nanoda,
                   nanoda_only_divergences=[], attempts=[], rewrites=0, bytes_changed=0)
        result = Result(data, row)
        start = self.frontend.extract_calls, self.frontend.dag_calls, self.stock.calls
        paper_source = self.frontend.cwd / module.source
        setup = self.frontend.cwd / (module.paper_setup or module.stock_setup)
        stock_setup = self.stock.cwd / module.stock_setup

        initial = None

        def verify(candidate=None):
            verdict = self.stock.verify(source, stock_setup, expected=data, candidate=candidate,
                                        lean_args=module.lean_args, weak_lean_args=module.weak_lean_args,
                                        observed=module.observed,
                                        generation=initial.key if candidate is not None else None)
            row["attempts"].append(dict(tier=row["tier"], **asdict(verdict)))
            return verdict

        try:
            if not force_export_dag:
                initial = verify()
                if initial.passed:
                    row.update(status="stock_pass", tier=0, failed=False)
                    if module.nanoda == "fail":
                        item = dict(module=module.name, source_sha256=row["source_sha256"])
                        self.nanoda_only_divergences.append(item)
                        row["nanoda_only_divergences"].append(item)
                    return result
                if initial.status != "fail":
                    row.update(status="stock_unknown", reason=initial.detail)
                    return result
                row.update(status="stock_fail", tier=1)
            else:
                row["tier"] = 2
            diagnostic = getattr(self.stock, "diagnostics", [])
            diagnostic = diagnostic if isinstance(diagnostic, list) else []
            record = module.heartbeat_record or hb.lake_record(self.frontend.cwd, module.name, paper_source, data)
            screen = row["heartbeat_screen"] = hb.screen(data.decode(), record, module.threshold)
            identity = None
            if self.cache and not force_export_dag and initial.key:
                identity = self.cache.identity(self.frontend, paper_source, setup, data, initial.key, screen, names)
                hit = self.cache.read(identity, data)
                if hit is not None:
                    decision = verify(hit.output)
                    if decision.passed:
                        if identity != self.cache.identity(
                                self.frontend, paper_source, setup, data, initial.key, screen, names):
                            raise ValueError("PaperLean inputs changed during cached repair")
                        row.update(hit.report, cached=True, failed=False, changed=True, status="adapted_stock_pass")
                        result.output, result.explicit_ir, result.dag_ir = hit.output, hit.explicit_ir, hit.dag_ir
                        return result
                    if decision.status == "unknown":
                        row.update(status="stock_unknown", reason=decision.detail)
                        return result
            flags = [d["name"] for d in screen["flagged_decls"]]
            explicit = result.explicit_ir = self.frontend.extract(paper_source, setup, data,
                                                                  heartbeat_decls=flags)
            if force_export_dag:
                result.dag_ir = self.frontend.export_dag(data, force_export_dag=True)
                row.update(status="diagnostic_export", failed=False,
                           exported_decls=[d["name"] for d in result.dag_ir["declarations"]])
                return result

            sites, timed_out = _diagnostic_sites(data, explicit, diagnostic)
            row["localized_decls"] = sites
            known = {d["name"] for d in explicit["declarations"]}
            if set(names) - known:
                raise ValueError("requested declaration absent from ExtractInfo")
            checked = {}

            def paper(candidate):
                if candidate not in checked:
                    checked[candidate] = self.frontend.verify_edit(
                        paper_source, setup, data, candidate, module.weak_lean_args + module.lean_args)
                return checked[candidate]

            previous = {data}
            for tier in (1, 2):
                if tier == 2:
                    selected = sorted(set(sites).intersection(
                        names or select_declarations(data, explicit, [*flags, *sites])))
                    if not selected:
                        break
                    row.update(tier=2, exported_decls=selected)
                    result.dag_ir = self.frontend.export_dag(data, selected)
                adapted, metrics = cli.adapt_source(data.decode(), explicit, result.dag_ir,
                                                    explicitizer_fn=_local_rules, verify_fn=paper,
                                                    verified_timeouts=timed_out)
                row["metrics"] = metrics
                candidate = adapted.encode()
                if candidate in previous:
                    continue
                previous.add(candidate)
                if metrics["paperlean_verify"]["verify_passed"] is not True:
                    raise RuntimeError("unverified candidate")
                verdict = verify(candidate)
                if verdict.passed:
                    result.output = candidate
                    row.update(failed=False, changed=True, status="adapted_stock_pass",
                               rewrites=sum(len(d["edits"]) for d in metrics["per_declaration"]),
                               bytes_changed=sum(d["orig_proof_bytes"] for d in metrics["per_declaration"]
                                                 if d["chosen_pass"] != "unchanged"))
                    if identity and identity == self.cache.identity(
                            self.frontend, paper_source, setup, data, initial.key, screen, names):
                        try:
                            self.cache.publish(identity, result)
                        except OSError as error:
                            row["cache_warning"] = str(error)
                    return result
                if verdict.status != "fail":
                    row.update(status="stock_unknown", reason=verdict.detail)
                    return result
                if tier == 1:
                    errors = self.stock.diagnostics
                    sites, timed_out = _diagnostic_sites(
                        candidate, explicit, errors if isinstance(errors, list) else [], metrics)
                    row["localized_decls"] = sites
            row["reason"] = "no distinct verified repair survived"
            return result
        except (ValueError, RuntimeError, OSError, KeyError, TypeError, subprocess.SubprocessError) as exc:
            row.update(status="error", reason=str(exc))
            return result
        finally:
            row.update(extract_calls=self.frontend.extract_calls - start[0],
                       dag_calls=self.frontend.dag_calls - start[1], stock_calls=self.stock.calls - start[2],
                       output_sha256=sha256_bytes(result.output))

    def run_batch(self, modules: Iterable[ModuleInput], **kwargs) -> list[Result]:
        """Use the normal build's topological order and already published objects."""
        return [self.process(module, **kwargs) for module in modules]
