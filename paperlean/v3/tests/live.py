"""Run the installed V3 engine against unmodified independent inputs."""
import base64
import hashlib
import hmac
import json
import os
from pathlib import Path
import secrets
import subprocess
import sys
import tempfile
from time import perf_counter


def sha(data):
    return hashlib.sha256(data).hexdigest()


def image(path):
    info = path.stat()
    return sha(path.read_bytes()), info.st_ino, info.st_mtime_ns


def run(runtime, stock, work):
    folder = work / "project"
    folder.mkdir()
    tool = runtime / "shared/lean/bin/paperlean"
    key = work / "key"
    key.touch(mode=0o600)
    key.write_bytes(secrets.token_bytes(32))
    source = folder / "Input.lean"
    setup = folder / "Input.setup.json"
    setup.write_text(json.dumps(dict(name="Input", isModule=False, options={},
                                     importArts={}, dynlibs=[], plugins=[])))
    req = dict(project_root=str(folder), source=source.name, setup=setup.name, module="Input",
               lean_path=[], stock_lean_root=str(stock), receipt_dir=str(work / "one"),
               receipt_key_file=str(key), scratch_dir=str(work / "scratch"))
    env = dict(PATH=os.defpath, LEAN_NUM_THREADS="4", LC_ALL="C.UTF-8")
    direct = [stock / "bin/lean", "--setup", setup, "-o", work / "standalone.olean", source]

    def check(label, status, **params):
        before = image(source)
        request = dict(req, pre_sha256=before[0]) | params
        start = perf_counter()
        proc = subprocess.run([tool, "stock-adapt-v3", "--request", "-"], cwd=folder,
                              input=json.dumps(request).encode(), capture_output=True, env=env, timeout=300)
        assert before == image(source), "source touched"
        assert proc.stdout, proc.stderr[-2000:]
        result = json.loads(proc.stdout)
        print(label, image(source), result["status"], result["stock_calls"], result["extract_calls"],
              result["dag_calls"], round(perf_counter()-start, 3), flush=True)
        assert result["status"] == status, (result, proc.stderr[-2000:])
        verified = status in ("native_pass", "adapted_pass")
        changed = status == "adapted_pass"
        assert proc.returncode == int(not verified)
        assert result["stock_verified"] is verified and result["source_modified"] is changed
        assert result["pre_sha256"] == before[0]
        if verified:
            receipt = result["stock_receipt"]
            msg = json.dumps(receipt["payload"], sort_keys=True, separators=(",", ":")).encode()
            assert hmac.compare_digest(hmac.digest(key.read_bytes(), msg, "sha256").hex(), receipt["hmac_sha256"])
            inputs = receipt["payload"]["inputs"]
            assert inputs["source_sha256"] == result["post_sha256"]
            assert inputs["stock_toolchain_commit"] == "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
        else:
            assert result["stock_receipt"] is None and result["diagnostics"]
        if not changed:
            assert "adapted_bytes_b64" not in result and result["post_sha256"] == before[0]
        if status == "native_pass":
            assert (result["extract_calls"], result["dag_calls"]) == (0, 0)
        return result

    source.write_bytes("-- λ\r\nimport Init\r\ntheorem ok (n : Nat) : n = n := by exact Eq.refl _".encode())
    fresh = check("native", "native_pass", nanoda="fail")
    assert fresh["stock_calls"] == 1 and len(fresh["nanoda_only_divergences"]) == 1
    assert check("receipt", "native_pass")["stock_calls"] == 0
    native = fresh["post_sha256"]
    supplied = check("supplied", "native_pass", nanoda_results={native: "fail"})
    assert supplied["stock_calls"] == 0
    assert supplied["nanoda_only_divergences"] == [dict(module="Input", source_sha256=native)]
    check("stale nanoda", "failed", nanoda_results={"0" * 64: "fail"})
    replay = check("independent replay", "native_pass", check_nanoda=True)
    assert replay["nanoda_check"]["source_sha256"] == native
    assert replay["nanoda_check"]["verdict"] == "pass" and not replay["nanoda_only_divergences"]
    check("bad closure", "failed", transitive_import_olean_closure_sha256="0" * 64)
    check("cancelled", "failed", cancelled=True)
    check("timeout", "timeout", timeout_s=0)
    source.write_bytes((Path(__file__).parent / "Repair.lean").read_bytes())
    assert subprocess.run(direct, cwd=folder, env=env, capture_output=True).returncode == 1
    # A below-threshold report and historical label must not suppress Stock.
    advisory = dict(module="Input", traceHash="old", format=1, decls=[], status="already_clean")
    first = check("repair", "adapted_pass", heartbeats=advisory)
    second = check("independent repair", "adapted_pass", heartbeats=advisory, receipt_dir=str(work / "two"))
    assert first == second, "independent responses differ"
    assert first["dag_calls"] == 0 and first["extract_calls"] == 1 and first["stock_calls"] == 2
    assert "RULE-TC-001" in first["applied_rules"]
    assert first["declaration_check"]["types_unchanged"] and first["declaration_check"]["added_sorry_ax"] == 0
    data = base64.b64decode(first["adapted_bytes_b64"], validate=True)
    assert sha(data) == first["post_sha256"] != first["pre_sha256"]
    cached = check("repair cache", "adapted_pass", heartbeats=advisory,
                   nanoda_results={first["pre_sha256"]: "fail"}, check_nanoda=True)
    assert cached["repair_cache_hit"] and cached["stock_calls"] == 2 and cached["extract_calls"] == 0
    assert cached["post_sha256"] == sha(data)
    assert cached["nanoda_check"]["source_sha256"] == sha(data)
    assert cached["nanoda_check"]["verdict"] == "pass" and not cached["nanoda_only_divergences"]
    # Simulate the owning caller publishing only into this test workspace.
    source.write_bytes(data)
    direct_result = subprocess.run(direct, cwd=folder, env=env, capture_output=True)
    assert direct_result.returncode == 0, direct_result.stdout
    post = check("post-image", "native_pass")
    assert post["stock_receipt"] == first["stock_receipt"] and post["stock_calls"] == 0
    source.write_text("import MissingFixtureDependency\n")
    check("missing import", "failed", nanoda="fail")
    print("run1 == run2; independent Stock exit 0", sha(data), first["declaration_check"], flush=True)


if __name__ == "__main__":
    runtime, stock = (Path(arg).resolve(strict=True) for arg in sys.argv[1:])
    with tempfile.TemporaryDirectory(dir=runtime) as stage:
        run(runtime, stock, Path(stage))
