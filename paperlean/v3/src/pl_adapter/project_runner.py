"""Verify completed build snapshots and return proposals to the publishing owner."""
from __future__ import annotations

import base64
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict
import json
import os
from pathlib import Path
import stat
import subprocess
import tempfile
from typing import Any

from . import official_heartbeats as hb
from . import nanoda
from .dataflow_v3 import BatchFrontend, Dataflow, ModuleInput, RepairCache
from .kernel_gate import KernelGate
from .edge_fixes_v3 import split_explicit_ir
from .ir import sha256_bytes
from .receipt_trust import ReceiptStore, StockKey, StockVerifier, canonical, compiler_args, digest

Json = dict[str, Any]


def _setup(value, root: Path, module: str, target: Path) -> tuple[Path, dict]:
    if value is None:
        default = (root / ".lake/build/ir").joinpath(*module.split(".")).with_suffix(".setup.json")
        if default.is_file():
            value = default
        elif default.with_suffix(".paperlean").is_file():
            raise ValueError("compact setup must be expanded by the PaperLean build hook")
        else:
            value = dict(name=module, isModule=False, options={}, importArts={}, dynlibs=[], plugins=[])
    if isinstance(value, dict):
        target.write_bytes(canonical(value))
    else:
        target = root / value
        value = json.loads(target.read_bytes())
    if value.get("name") != module:
        raise ValueError("setup and requested module disagree")
    return target, value


def _search(raw, root: Path, sysroots: tuple[Path, ...]) -> list[Path]:
    if raw is None:
        raw = os.environ.get("LEAN_PATH") or [root / ".lake/build/lib/lean",
            *sorted((root / ".lake/packages").glob("*/.lake/build/lib/lean"))]
    if isinstance(raw, str):
        raw = raw.split(os.pathsep)
    # Each compiler appends its own core library. Never let the PaperLean
    # installation in the build environment shadow Stock Init / Lean modules.
    paths = [(root / p).resolve() for p in raw if p]
    return list(dict.fromkeys(p for p in paths if p not in sysroots))


def _store(req: Json, root: Path) -> tuple[ReceiptStore, RepairCache | None]:
    store = req.get("receipt_dir") or os.getenv("PAPERLEAN_STOCK_RECEIPT_DIR")
    key_file = req.get("receipt_key_file") or os.getenv("PAPERLEAN_STOCK_RECEIPT_KEY")
    if not store and not key_file:
        return ReceiptStore(), None
    if not store or not key_file:
        raise ValueError("both receipt_dir and receipt_key_file are required")
    directory = (root / store).resolve()
    path = (root / key_file).resolve(strict=True)
    if path.is_relative_to(directory) or path.stat().st_mode & 0o077:
        raise ValueError("use a private key file outside the receipt store")
    secret = path.read_bytes()
    receipts = ReceiptStore(directory, key=secret)
    return receipts, RepairCache(directory / "repairs", secret)


def _record(value, root: Path, module: str):
    if isinstance(value, (str, Path)):
        try:
            value = json.loads((root / value).read_bytes())
        except (OSError, ValueError):
            return None
    return hb.validated_record(value, module) if isinstance(value, dict) else None


def _source(root: Path, source: str | Path) -> Path:
    path = root / source
    if (path.suffix != ".lean" or path.resolve(strict=True) != path
            or not path.is_relative_to(root) or not stat.S_ISREG(path.lstat().st_mode)):
        raise ValueError("expected a regular Lean source inside the workspace")
    return path


def _run(req: Json, paper: Path, scratch: Path, reply: Json) -> None:
    root = Path(req.get("project_root") or ".").resolve(strict=True)
    source = _source(root, req["source"])
    relative = source.relative_to(root)
    data = source.read_bytes()
    pre = sha256_bytes(data)
    reply.update(pre_sha256=pre, post_sha256=pre)
    if req.get("pre_sha256", pre) != pre:
        raise ValueError("stale source digest")
    if "source_bytes" in req and req["source_bytes"] != data:
        raise ValueError("stale source snapshot")
    if "source_bytes_b64" in req and base64.b64decode(req["source_bytes_b64"], validate=True) != data:
        raise ValueError("stale source snapshot")
    if req.get("cancelled"):
        raise ValueError("cancelled")
    mode = nanoda.validate_request(req)
    reply["nanoda_mode"] = mode
    module = req.get("module")
    if not module and req.get("setup"):
        supplied = req["setup"]
        module = (supplied if isinstance(supplied, dict) else json.loads((root / supplied).read_bytes()))["name"]
    module = module or ".".join(relative.with_suffix("").parts)
    if any(not part or "/" in part for part in module.split(".")):
        raise ValueError("invalid module name")
    reply.update(module=module, file=relative.as_posix())
    stock = Path(req.get("stock_lean_root") or os.getenv("PAPERLEAN_STOCK_ROOT") or
                 Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0").resolve(strict=True)
    cwd = (root / req.get("stock_cwd", ".")).resolve(strict=True)
    if cwd != root and _source(cwd, relative).read_bytes() != data:
        raise ValueError("Stock and PaperLean source snapshots disagree")
    setup, paper_config = _setup(req.get("setup"), root, module, scratch / "paper.json")
    if req.get("stock_setup") is not None:
        stock_setup, stock_config = _setup(req["stock_setup"], cwd, module, scratch / "stock.json")
        for field in ("options", "isModule", "package"):
            if stock_config.get(field) != paper_config.get(field):
                raise ValueError(f"Stock and PaperLean setup disagree on {field}")
    else:
        stock_setup, stock_config = setup, paper_config
    if stock_config.get("plugins") or stock_config.get("dynlibs"):
        raise ValueError("Stock setup requires a standalone plugin-free build")
    libs = paper / "lib/lean", stock / "lib/lean"
    search = _search(req.get("lean_path"), root, libs)
    stock_search = _search(req.get("stock_lean_path", req.get("lean_path")), cwd, libs)
    env = {k: v for k, v in os.environ.items()
           if k.startswith(("PAPERLEAN_", "LEAN_")) and not k.startswith("PAPERLEAN_STOCK_")}
    env.update(LEAN_PATH=os.pathsep.join(map(str, search)), LC_ALL="C.UTF-8")
    observed = [cwd / p for p in req.get("observed", [])]
    observed.extend(cwd / p for p in ("lakefile.toml", "lakefile.lean", "lake-manifest.json",
                                     "lean-toolchain") if (cwd / p).is_file())
    args = compiler_args(req.get("lean_args", []))
    weak = compiler_args(req.get("weak_lean_args", []))
    # An existing build object is a second comparison baseline only. It
    # cannot certify its own source, imports, or either compiler's verdict.
    build_object = root / req["olean"] if req.get("olean") else None
    spec = ModuleInput(module, relative, stock_setup, setup, args, weak, tuple(observed),
                       heartbeat_record=_record(req.get("heartbeats"), root, module), expected=data)
    timeout = float(req.get("timeout_s", 900))
    if timeout <= 0:
        raise TimeoutError("verification timed out")
    receipts, cache = _store(req, root)
    with StockVerifier(stock / "bin/lean", cwd, scratch, lean_path=stock_search, receipts=receipts,
                       timeout=timeout) as verifier, \
         BatchFrontend(paper / "bin/lean", root, scratch, env, timeout=timeout) as front:
        if req.get("stock_toolchain_commit", verifier.commit) != verifier.commit:
            raise ValueError("wrong Stock toolchain commit")
        verifier.expected_closure_digest = req.get("transitive_import_olean_closure_sha256")
        verifier.expected_setup_digest = req.get("setup_options_sha256")
        verifier.context_digest = digest(req.get("build_context", {}))
        gate = verifier.gate = KernelGate(
            verifier, front, module, source, setup, weak + args, data, mode, build_object,
            req.get("olean_sha256"),
            separate_tree=(stock_setup != setup or cwd != root or stock_search != search))
        result = Dataflow(verifier, front, cache=cache).process(spec)
        row = result.report
        if gate.proposal is not None and not row["failed"]:
            # Stage one may have changed source spans. The analyzer consumed
            # exactly that Stock-passing image and its corresponding export.
            reply.update(nanoda_before=gate.check, nanoda_changes=gate.changes)
            generation = StockKey(**row["attempts"][0]["key"])
            decision = verifier.verify(relative, stock_setup, expected=data, candidate=gate.proposal,
                                       lean_args=args, weak_lean_args=weak, observed=tuple(observed),
                                       generation=generation)
            row["attempts"].append(asdict(decision))
            if gate.previous_context_check:
                reply["nanoda_previous_context"] = gate.previous_context_check
            if decision.passed and gate.dual is not None:
                result.output = gate.proposal
                row.update(status="adapted_stock_pass", changed=True)
            else:
                reason = decision.detail or "nanoda rejected the repaired proof"
                row.update(failed=True, reason=reason)
                if not gate.boundaries:
                    gate.boundaries = [dict(module=module, code="KBOUNDARY-3", reason=reason)]
        reply.update(extract_calls=front.extract_calls, dag_calls=front.dag_calls,
                     stock_calls=verifier.calls, exported_decls=row.get("exported_decls", []))
        if mode != "off":
            reply["timings_ns"] = gate.timings
        if gate.boundaries:
            reply.update(status="boundary", uncovered_boundaries=gate.boundaries)
            if gate.check:
                reply["nanoda_check"] = gate.check
        if row["failed"]:
            detail = row.get("reason") or "Stock verification did not pass"
            reply["diagnostics"] = [detail, *verifier.diagnostics]
            if row["status"] == "stock_fail":
                reply["status"] = "boundary"
            if "timed out" in detail.lower() or "invalid stock timeout" in detail.lower():
                reply["status"] = "timeout"
            return
        post = sha256_bytes(result.output)
        changed = post != pre
        if (row["status"] != ("adapted_stock_pass" if changed else "stock_pass")
                or (changed and not gate.audit) or source.read_bytes() != data):
            raise ValueError("inconsistent verification or stale input")
        last = row["attempts"][-1]
        if last["status"] != "pass" or last["key"]["source_sha256"] != post:
            raise ValueError("Stock receipt does not cover the proposed bytes")
        if mode == "auto_repair" and gate.dual is None:
            raise ValueError("no dual-kernel receipt for accepted image")
        receipt = verifier.receipt(last["key"])
        reply.update(nanoda.report(req, module, pre, post, gate.check))
        if changed:
            rules = {change["rule"] for change in gate.changes}
            if result.explicit_ir is not None:
                _, telemetry = split_explicit_ir(result.explicit_ir, data)
                reply["rule_ir_sha256"] = telemetry["rule_ir_sha256"]
                rules.update(rule for d in row["metrics"]["per_declaration"] for rule in d["rule_ids"])
            if gate.changes:
                reply["rule_ir_sha256"] = digest([reply.get("rule_ir_sha256"), gate.changes])
            reply.update(adapted_bytes_b64=base64.b64encode(result.output).decode("ascii"),
                         applied_rules=sorted(rules), declaration_check=gate.audit)
        if gate.dual:
            if gate.dual["payload"]["inputs"]["source_sha256"] != post:
                raise ValueError("dual-kernel receipt for a different source")
            reply.update(dual_receipt=gate.dual, nanoda_verified=True)
        reply.update(status="adapted_pass" if changed else "native_pass", stock_verified=True,
                     stock_receipt=receipt, post_sha256=post, stock_evidence=last["evidence"],
                     source_modified=changed, repair_cache_hit=row.get("cached", False),
                     setup_options_sha256=last["key"]["lean_options_and_setup_digest"],
                     transitive_import_olean_closure_sha256=last["key"]["transitive_import_olean_closure_digest"])


def _adapt_one(request: Json, paper: Path) -> Json:
    reply = dict(status="failed", source_modified=False, stock_verified=False, stock_receipt=None,
                 nanoda_verified=False, dual_receipt=None,
                 pre_sha256=None, post_sha256=None, applied_rules=[], dag_calls=0, extract_calls=0,
                 stock_calls=0, diagnostics=[], nanoda_only_divergences=[])
    try:
        scratch = Path(request.get("scratch_dir") or tempfile.gettempdir())
        scratch.mkdir(parents=True, exist_ok=True, mode=0o700)
        with tempfile.TemporaryDirectory(prefix="check-", dir=scratch) as tmp:
            _run(request, paper, Path(tmp).resolve(), reply)
    except (OSError, RuntimeError, ValueError, TypeError, AttributeError, KeyError, IndexError,
            subprocess.SubprocessError) as exc:
        reply["status"] = "timeout" if isinstance(exc, (TimeoutError, subprocess.TimeoutExpired)) else "failed"
        reply.update(stock_verified=False, source_modified=False, stock_receipt=None,
                     nanoda_verified=False, dual_receipt=None,
                     post_sha256=reply["pre_sha256"], diagnostics=[str(exc)])
        reply.pop("adapted_bytes_b64", None)
    return reply


def adapt(request: Json, paper: Path) -> Json:
    """Verify a single request or independent modules of an immutable build.

    Keep the serial JSONL sessions, artifact indexes and compilation scratch
    private to each task. Ordered results never depend on completion order.
    """
    if "modules" not in request:
        return _adapt_one(request, paper)
    defaults = dict(request)
    modules = defaults.pop("modules")
    workers = defaults.pop("max_workers", 4)
    if type(workers) is not int or not 1 <= workers <= 32:
        raise ValueError("max_workers must be an integer between 1 and 32")
    if not isinstance(modules, list) or not modules or any(
            not isinstance(m, dict) or "modules" in m for m in modules):
        raise ValueError("modules must be a nonempty array of module requests")
    with ThreadPoolExecutor(max_workers=workers) as pool:
        rows = list(pool.map(lambda m: _adapt_one(defaults | m, paper), modules))
    return dict(results=rows, stock_verified=all(r["stock_verified"] for r in rows),
                nanoda_verified=all(r["nanoda_verified"] for r in rows))
