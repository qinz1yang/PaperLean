"""Run python3 -B dual_kernel.py RUNTIME STOCK_ROOT against a complete installation.

The pinned four-thread nanoda binary sets its own 16 MiB worker stacks. Run in
a private temporary directory and disable core files for the expected aborts.
"""
import base64
from concurrent.futures import ThreadPoolExecutor
import hmac
import json
import os
from pathlib import Path
import resource
import secrets
import subprocess
import sys
import tempfile

from live import image, sha

FIXTURES = Path(__file__).resolve().with_suffix("")
ENV = dict(PATH=os.defpath, LEAN_NUM_THREADS="4", LC_ALL="C.UTF-8")
# Each entry names the declaration to replay independently from the adapter.
CASES = {
    "Cheap": ("Cursor.same", []),
    "Limit": ("Quota.admissible", []),
    "Repair": ("Heldout.Mix.localMixer", ["RULE-TC-001"]),
    "Look": ("Sheets.synced", ["KRULE-1"]),
    "Alias": ("Sequence.ext", ["KRULE-2"]),
    "Decoder": ("Packet.check", ["KRULE-1"]),
    "Transport": ("Sensor.result", ["KRULE-3"]),
    "Records": ("Catalog.sameKey", ["KRULE-4"]),
    "Combined": ("Sheets.synced", ["RULE-TC-001", "KRULE-1"]),
}


def standalone(stock, source, decl, expect):
    """Check Stock admission, C++ replay and nanoda without trusting the adapter."""
    env = dict(ENV, PATH=str(stock / "bin") + os.pathsep + os.defpath, LEAN_PATH=str(source.parent))

    def command(tool, *args, code=0):
        proc = subprocess.run([stock / "bin" / tool, *args], cwd=source.parent, env=env,
                              capture_output=True, timeout=120)
        rc = proc.returncode if proc.returncode >= 0 else 128 - proc.returncode
        assert rc == code, (source.name, tool, rc, proc.stdout[-500:], proc.stderr[-500:])
        if code == 134:
            assert b"overflowed its stack" in proc.stderr, proc.stderr
        return proc.stdout

    out = command("lean", "-o", source.with_suffix(".olean"), source.name, code=1 if expect == 1 else 0)
    if expect == 1:
        assert b"heartbeat" in out or b"timeout" in out, out
        return
    export = source.with_suffix(".export")
    export.write_bytes(command("leanexport", source.stem, "--", decl))
    command("leanchecker", "--from-export", export)
    cfg = source.with_suffix(".json")
    cfg.write_text(json.dumps(dict(export_file_path=export.name, use_stdin=False, num_threads=4,
        permitted_axioms=["propext", "Classical.choice", "Quot.sound"],
        nat_extension=True, string_extension=True, unpermitted_axiom_hard_error=True,
        pp_to_stdout=True, print_success_message=True)))
    result = command("nanoda_bin", cfg, code=expect)
    if expect == 0:
        assert b"declarations with no errors" in result, result


def check_receipts(row, key, nanoda):
    for name in ("stock_receipt", "dual_receipt"):
        envelope = row[name]
        payload = envelope["payload"]
        raw = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()
        assert hmac.compare_digest(hmac.digest(key.read_bytes(), raw, "sha256").hex(),
                                   envelope["hmac_sha256"])
        inputs = payload["inputs"]
        assert inputs["source_sha256"] == row["post_sha256"]
        assert inputs["stock_toolchain_commit"] == "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
        assert inputs["lean_options_and_setup_digest"] == row["setup_options_sha256"]
        assert inputs["transitive_import_olean_closure_digest"] == row["transitive_import_olean_closure_sha256"]
        if name == "dual_receipt":
            assert inputs["nanoda_sha256"] == nanoda
            assert payload["stock_verified"] is payload["nanoda_verified"] is True


def run(runtime, stock, work):
    root = work / "project"
    root.mkdir()
    key = work / "key"
    key.touch(mode=0o600)
    key.write_bytes(secrets.token_bytes(32))
    nanoda = sha((stock / "bin/nanoda_bin").read_bytes())
    assert nanoda == "8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8"
    tool = runtime / "shared/lean/bin/paperlean"

    def adapt(source, status, *flags, **opts):
        pre = image(source)
        req = dict(source=source.name, pre_sha256=pre[0], lean_path=[], stock_lean_root=str(stock),
                   receipt_dir=str(work / "receipts"), receipt_key_file=str(key),
                   scratch_dir=str(work / "scratch"), **opts)
        proc = subprocess.run([tool, "stock-adapt-v3", "--request", "-", *flags], cwd=root,
                              env=ENV, input=json.dumps(req).encode(), capture_output=True, timeout=300)
        assert pre == image(source), f"{source.name} touched by adapter"
        assert proc.stdout, proc.stderr[-1000:]
        row = json.loads(proc.stdout)
        assert row["pre_sha256"] == pre[0]
        assert row["status"] == status, (source.name, row, proc.stderr[-1000:])
        assert proc.returncode == int(status == "boundary")
        assert row["source_modified"] is (status == "adapted_pass")
        if status != "adapted_pass":
            assert row["post_sha256"] == pre[0] and "adapted_bytes_b64" not in row
        return row

    repair = (FIXTURES.parent / "Repair.lean").read_bytes()
    look = (FIXTURES / "Look.lean").read_bytes()
    tail = look.removeprefix(b"import Init\n")

    def check_case(name):
        decl, rules = CASES[name]
        source = root / (name + ".lean")
        if name in ("Repair", "Combined"):
            source.write_bytes(repair + (tail if name == "Combined" else b""))
            standalone(stock, source, decl, 1)
        else:
            source.write_bytes((FIXTURES / source.name).read_bytes())
            standalone(stock, source, decl, 134 if rules else 0)
        if name == "Look":
            off = adapt(source, "native_pass", "--nanoda-mode", "off")
            assert not off.get("dual_receipt") and "nanoda_check" not in off
            report = adapt(source, "native_pass", "--check-nanoda", "--nanoda-mode", "report_only",
                           nanoda_results={image(source)[0]: "fail"})
            assert report["stock_verified"] and not report["nanoda_verified"]
            assert report["nanoda_check"]["returncode"] == 134 and not report.get("dual_receipt")
            assert report["nanoda_only_divergences"] == [dict(module=name, source_sha256=image(source)[0])]
            print("Look off, report_only with one divergence", flush=True)

        row = adapt(source, "adapted_pass" if rules else "native_pass", "--check-nanoda")
        assert row["stock_verified"] is row["nanoda_verified"] is True
        assert row["nanoda_check"]["source_sha256"] == row["post_sha256"]
        assert row["nanoda_check"]["returncode"] == 0 and not row["nanoda_only_divergences"]
        assert row["stock_calls"] >= 1 and row["dag_calls"] == 0
        check_receipts(row, key, nanoda)
        if rules:
            assert set(rules) <= set(row["applied_rules"])
            audit = row["declaration_check"]
            assert audit["types_unchanged"] and audit["theorems"] > 0
            assert audit["added_axioms"] == audit["added_sorry_ax"] == 0
            if any(rule.startswith("KRULE") for rule in rules):
                before = row["nanoda_before"]
                assert before["verdict"] == "fail" and before["returncode"] == 134
                assert (before["source_sha256"] != row["pre_sha256"]) == (name == "Combined")
            # Simulate the source owner's publication inside this test workspace.
            data = base64.b64decode(row["adapted_bytes_b64"], validate=True)
            assert sha(data) == row["post_sha256"] != row["pre_sha256"]
            source.write_bytes(data)
            standalone(stock, source, decl, 0)
        else:
            assert row["extract_calls"] == 0 and not row["applied_rules"]

        cached = adapt(source, "native_pass", check_nanoda=True, nanoda_mode="auto_repair")
        assert cached["stock_calls"] == cached["extract_calls"] == cached["dag_calls"] == 0
        assert cached["dual_receipt"] == row["dual_receipt"]
        assert cached["nanoda_verified"] and cached["stock_verified"]
        print(name, row["status"], row["applied_rules"], "Stock/C++/nanoda exit 0",
              "signed reuse, zero touch", image(source), flush=True)

    with ThreadPoolExecutor(max_workers=5) as pool:
        list(pool.map(check_case, CASES))

    # A protected type and an unsupported tactic layout both accompany an
    # actual nanoda failure. Neither may produce a partially repaired proposal.
    boundary = (FIXTURES / "Limit.lean").read_bytes() + tail
    layout = look.replace(b"  exact congrArg", b"  -- keep this comment\n  exact congrArg")
    for code, data in [("KBOUNDARY-1", boundary), ("KBOUNDARY-2", layout)]:
        source = root / "Boundary.lean"
        source.write_bytes(data)
        row = adapt(source, "boundary", "--check-nanoda")
        assert not row["stock_verified"] and not row["nanoda_verified"]
        assert not row["stock_receipt"] and not row.get("dual_receipt")
        assert code in {item["code"] for item in row["uncovered_boundaries"]}, row
        print(code, "rejected, zero touch", flush=True)


if __name__ == "__main__":
    runtime, stock = (Path(arg).resolve(strict=True) for arg in sys.argv[1:])
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    with tempfile.TemporaryDirectory() as stage:
        run(runtime, stock, Path(stage).resolve())
