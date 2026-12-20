"""Source-bound replay of the exact object emitted by Stock Lean."""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import signal
import subprocess
from time import monotonic_ns

from .ir import sha256_bytes
from .receipt_trust import FileHashes, StockVerifier, canonical

# These are the Stock release's tools, separate from the PaperLean runtime.
_TOOLS = {
    "leanexport": "8298d4412a1f8986b5dbfd1d9925211778d8d320fc47b72040c8fdfdd5b603d5",
    "nanoda_bin": "8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8",
}


def validate_request(req: dict) -> str:
    if type(req.get("check_nanoda", False)) is not bool:
        raise ValueError("check_nanoda must be a boolean")
    mode = req.get("nanoda_mode", "auto_repair" if req.get("check_nanoda") else "off")
    if mode not in ("auto_repair", "report_only", "off"):
        raise ValueError("invalid nanoda_mode")
    if "check_nanoda" in req and req["check_nanoda"] != (mode != "off"):
        raise ValueError("conflicting check_nanoda and nanoda_mode")
    results = req.get("nanoda_results", {})
    if not isinstance(results, dict) or any(
        not isinstance(k, str) or not re.fullmatch("[0-9a-f]{64}", k) or v not in ("pass", "fail")
        for k, v in results.items()
    ):
        raise ValueError("expected SHA-256 keys and pass/fail values in nanoda_results")
    return mode


def report(req: dict, module: str, pre: str, post: str, checked: dict) -> dict:
    """Apply advisory input only to the accepted image. Never duplicate a failure."""
    supplied = req.get("nanoda_results", {})
    if supplied and pre not in supplied and post not in supplied:
        raise ValueError("nanoda_results do not cover this source")
    failed = supplied.get(post, req.get("nanoda") if pre == post else None) == "fail"
    result = {}
    if validate_request(req) != "off":
        if checked.get("source_sha256") != post:
            raise ValueError("nanoda replay does not cover the verified bytes")
        result["nanoda_check"] = checked
        failed = failed or checked["verdict"] == "fail"
    if failed:
        result["nanoda_only_divergences"] = [dict(module=module, source_sha256=post)]
    return result


def tool_hashes(stock: StockVerifier) -> dict:
    files = FileHashes()
    for name, pin in _TOOLS.items():
        tool = stock.binary.parent / name
        if tool.resolve(strict=True) != tool or files.file(tool) != pin:
            raise ValueError(f"Stock release fingerprint mismatch for {name}")
    return dict(nanoda_sha256=_TOOLS["nanoda_bin"], leanexport_sha256=_TOOLS["leanexport"])


def replay_env(stock: StockVerifier, work: Path) -> dict:
    # leanexport takes no --setup. Recreate explicitly assigned packages
    # from the very artifact chains that were hashed by the Stock verifier.
    overlay = work / "imports"
    paths = [str(work), str(overlay) if overlay.is_dir() else "", stock.env["LEAN_PATH"]]
    return dict(stock.env, LEAN_PATH=os.pathsep.join(filter(None, paths)))


def _imports(stock: StockVerifier, work: Path, module: str) -> list[str]:
    package = module.split(".")[0]
    context = []
    for name, (parts, chains) in stock.index.resolved.items():
        primary = chains[0][0]
        if parts[0] in stock.index.explicit_packages:
            base = (work / "imports").joinpath(*parts)
            primary = Path(str(base) + ".olean")
            base.parent.mkdir(parents=True, exist_ok=True)
            for chain, exts in zip(chains, ((".olean", ".olean.server", ".olean.private"),
                                            (".ir.sig", ".ir"))):
                if len(chain) > len(exts):
                    raise ValueError(f"invalid replay artifacts for {name}")
                for path, ext in zip(chain, exts):
                    Path(str(base) + ext).symlink_to(path)
        if parts[0] == package:
            context.append(str(primary))
    return sorted(context)


def select_roots(paper: Path, stock: StockVerifier, obj: Path, module: str) -> tuple[list[str], list[str]]:
    """Select named safe declarations and imported witnesses from this exact object."""
    work = obj.parent
    tool_hashes(stock)
    reader = paper / "bin/pl-verify-decls"
    if reader.resolve(strict=True) != reader or os.pathsep in str(work):
        raise ValueError("invalid export reader or search path")
    env = dict(LEAN_SYSROOT=str(paper), LD_LIBRARY_PATH=str(paper / "lib/lean"))

    def read_roots(flag, inputs=None):
        probe = subprocess.run([reader, flag, obj], cwd=work, env=env, input=inputs,
                               capture_output=True, timeout=stock.timeout)
        if probe.returncode or b"PANIC" in probe.stderr:
            raise RuntimeError(f"cannot read Stock object for nanoda: {probe.stderr[-500:]!r}")
        names = json.loads(probe.stdout)
        if not isinstance(names, list) or any(
                not isinstance(n, str) or not n or n.startswith("--") for n in names):
            raise ValueError("invalid leanexport declaration list")
        return names

    # leanexport interns alpha-equivalent lambdas by first occurrence. A
    # module in isolation can miss a divergence present in the project DAG.
    roots = read_roots("--export-roots")
    imports = _imports(stock, work, module)
    context = read_roots("--context-roots", canonical(imports)) if imports else []
    return sorted(roots), sorted(set(context))


def export_object(stock: StockVerifier, obj: Path, selection: list[str], name: str) -> Path:
    work, tools = obj.parent, stock.binary.parent
    env = replay_env(stock, work)
    export = work / (name + ".export")
    with export.open("xb") as output:
        proc = subprocess.run([tools / "leanexport", obj.stem, "--", *selection],
                              cwd=work, env=env, stdin=subprocess.DEVNULL, stdout=output,
                              stderr=subprocess.PIPE, timeout=stock.timeout)
    if proc.returncode or b"PANIC" in proc.stderr or not export.stat().st_size:
        raise RuntimeError(f"Stock export failed: {proc.stderr[-500:]!r}")
    return export


def replay(stock: StockVerifier, data: bytes, export: Path, roots: int, timing: dict,
           *, label: str = "nanoda_bin") -> dict:
    # The pinned binary sets 16 MiB worker stacks. The verifier constructs
    # its own environment and never forwards the caller's Rust overrides.
    work = export.parent
    files = FileHashes()
    digest = files.file(export)
    config = export.with_suffix(".json")
    config.write_bytes(canonical(dict(export_file_path=export.name, use_stdin=False, num_threads=2,
        permitted_axioms=["propext", "Classical.choice", "Quot.sound"],
        nat_extension=True, string_extension=True, unpermitted_axiom_hard_error=True,
        pp_to_stdout=True, print_success_message=True)))
    start = monotonic_ns()
    proc = subprocess.run([stock.binary.parent / "nanoda_bin", config], cwd=work, env=stock.env,
                          stdin=subprocess.DEVNULL, capture_output=True, timeout=stock.timeout)
    timing[label] = [start, monotonic_ns()]
    tool_hashes(stock)
    if files.file(export) != digest:
        raise ValueError("export changed during replay")
    if proc.returncode == 0:
        success = re.search(rb"(?m)^Checked ([0-9]+) declarations with no errors$", proc.stdout)
        if not success or (roots and int(success[1]) == 0):
            raise RuntimeError("missing complete nanoda success report")
    if proc.returncode < 0 and not (
        proc.returncode == -signal.SIGABRT and (b"stack overflow" in proc.stderr
                                                or b"overflowed its stack" in proc.stderr)
    ):
        raise RuntimeError(f"nanoda interrupted by signal {-proc.returncode}")
    code = proc.returncode if proc.returncode >= 0 else 128 - proc.returncode
    return dict(source_sha256=sha256_bytes(data), export_sha256=digest,
                verdict="fail" if proc.returncode else "pass", returncode=code,
                roots=roots, stack_bytes=16 << 20, num_threads=2)
