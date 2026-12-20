"""Check staged compiler outputs before signing a repair receipt."""
from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess


def verify_declarations(binary: Path, original: Path, paper: Path, stock: Path,
                        *, timeout: float = 900, worker_baseline: bool = False) -> dict:
    """Require exact types except for the supplemental worker object check."""
    root = binary.resolve(strict=True).parent.parent
    tool = root / "bin/pl-verify-decls"
    if tool.resolve(strict=True) != tool:
        raise ValueError("redirected declaration checker")
    env = dict(PATH=str(root / "bin") + os.pathsep + os.defpath,
               LEAN_SYSROOT=str(root), LD_LIBRARY_PATH=str(root / "lib/lean"))
    flags = ["--worker-baseline"] if worker_baseline else []
    proc = subprocess.run([tool, *flags, original, paper, stock], capture_output=True,
                          env=env, timeout=timeout)
    if proc.returncode or b"PANIC" in proc.stderr:
        detail = proc.stderr.decode(errors="replace")[-1000:]
        raise RuntimeError(f"declaration check failed ({proc.returncode}): {detail}")
    report = json.loads(proc.stdout)
    verified = "worker_baseline" if worker_baseline else "types_unchanged"
    if (not isinstance(report, dict) or type(report.get("theorems")) is not int
            or report["theorems"] < 0 or report.get(verified) is not True
            or type(report.get("added_axioms")) is not int or report["added_axioms"] != 0
            or type(report.get("added_sorry_ax")) is not int or report["added_sorry_ax"] != 0):
        raise RuntimeError("invalid declaration check result")
    return report
