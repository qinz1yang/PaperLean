"""Measure overlapping real compiler and checker operations on one monotonic clock."""
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import tempfile

from live import image


def overlap(left, right):
    return max(0, min(left[1], right[1]) - max(left[0], right[0]))


def run(runtime, stock, work):
    tests = Path(__file__).resolve().parent
    native = b"import Init\ntheorem nativeOk : True := by trivial\n"
    look = (tests / "dual_kernel/Look.lean").read_bytes()
    combined = (tests / "Repair.lean").read_bytes() + look.removeprefix(b"import Init\n")
    # Give one Stock worker a longer independent elaboration while the
    # shorter modules already have an object ready for nanoda.
    long = native + "".join(f"theorem e{i} (n : Nat) : n + {i} = n + {i} := rfl\n"
                            for i in range(7000)).encode()
    sources = dict(Native=native, Longer=long, Look=look, Combined=combined)
    for name, data in sources.items():
        (work / f"{name}.lean").write_bytes(data)
    before = {p: image(p) for p in work.glob("*.lean")}
    request = dict(modules=[dict(source=name + ".lean") for name in sources],
                   lean_path=[], stock_lean_root=str(stock), check_nanoda=True, max_workers=4)
    tool = runtime / "shared/lean/bin/paperlean"
    proc = subprocess.run([tool, "stock-adapt-v3", "--request", "-"], cwd=work,
                          env=dict(PATH=os.defpath, LEAN_NUM_THREADS="4", LC_ALL="C.UTF-8"),
                          input=json.dumps(request).encode(), capture_output=True, timeout=600)
    result = json.loads(proc.stdout)
    rows = result["results"]
    assert not proc.returncode and result["stock_verified"] and result["nanoda_verified"], [
        (r["module"], r["status"], r["diagnostics"]) for r in rows]
    assert list(sources) == [r["module"] for r in rows]
    assert before == {p: image(p) for p in before}
    assert [r["status"] for r in rows] == ["native_pass"] * 2 + ["adapted_pass"] * 2
    assert {"RULE-TC-001", "KRULE-1"}.issubset(rows[-1]["applied_rules"])
    spans = {r["module"]: r["timings_ns"] for r in rows}
    combined = spans["Combined"]
    assert len(combined) == 3 and "leanexport" not in combined[0]
    windows = [(m, t) for m, values in spans.items() for t in values]
    across = max(overlap(a["stock"], b["nanoda_bin"]) for m, a in windows
                 for n, b in windows if m != n and "nanoda_bin" in b)
    within = max(overlap(t["declarations"], (t["selection"][0], t["leanexport"][1]))
                 for _, t in windows if "leanexport" in t)
    compilers = overlap(combined[-1]["paper_candidate"], combined[-1]["stock"])
    report = dict(timings_ns=spans,
                  stock_nanoda_overlap_ns=across, declarations_export_pipeline_overlap_ns=within,
                  candidate_compilers_overlap_ns=compilers, zero_touch=True,
                  applied_rules={r["module"]: r["applied_rules"] for r in rows})
    print(json.dumps(report, sort_keys=True), flush=True)
    assert min(across, within, compilers) > 0


if __name__ == "__main__":
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    runtime, stock = (Path(arg).resolve(strict=True) for arg in sys.argv[1:])
    with tempfile.TemporaryDirectory() as stage:
        run(runtime, stock, Path(stage))
