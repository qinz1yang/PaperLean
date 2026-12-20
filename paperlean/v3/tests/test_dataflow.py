"""Run the real compiler regression with A3_STOCK_LEAN and A3_PAPERLEAN."""
from __future__ import annotations

from dataclasses import asdict, replace
import json
import os
from pathlib import Path
import secrets
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import Mock, patch

ROOT = Path(__file__).resolve().parents[1]
installed = os.getenv("A3_PAPERLEAN")
sys.path.insert(0, str((Path(installed).resolve().parents[1] / "lib/paperlean-v3" if installed else ROOT) / "src"))

from pl_adapter.dataflow_v3 import (BatchFrontend, Dataflow, ModuleInput,
                                     select_declarations, _diagnostic_sites)
from pl_adapter.ir import sha256_bytes
from pl_adapter import official_heartbeats as hb
from pl_adapter.receipt_trust import (ImportIndex, ReceiptStore, StockKey, StockVerifier, Verdict,
                                      canonical, digest)


def setup(root, name, **kw):
    file = root / f"{name}.setup.json"
    file.write_bytes(canonical(dict(name=name, isModule=False, options={}, importArts={},
                                    plugins=[], dynlibs=[]) | kw))
    return file


class Workspace(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.key = secrets.token_bytes(32)
        self.store = ReceiptStore(self.root / "receipts", key=self.key)
        self.source = self.root / "Root.lean"
        self.original = "-- λ\r\nimport B\r\ntheorem goal : True := by trivial\r\n".encode()
        self.source.write_bytes(self.original)
        self.setup = setup(self.root, "Root")
        self.module = ModuleInput("Root", self.source, self.setup)


class ReceiptTests(Workspace):
    """Use the real verifier policy with a tiny compiled graph test double."""

    def setUp(self):
        super().setUp()
        for name in ("A", "B", "C"):
            (self.root / f"{name}.olean").write_bytes(name.encode())
        self.edges = 0

        def metadata(op, **params):
            if op == "header":
                config = json.loads(Path(params["setup"]).read_bytes())
                return dict(roots=[["B", ["B"]]], setup=config)
            self.assertEqual(op, "edges")
            self.edges += len(params["chains"])
            return [[["A", ["A"]]] if Path(chain[0]).stem == "B" else []
                    for chain in params["chains"]]

        index = ImportIndex(self.root, [self.root], metadata)
        fake = Mock(index=index)
        with patch.object(StockVerifier, "_validate_binary"), \
             patch("pl_adapter.dataflow_v3.BatchFrontend", return_value=fake), \
             patch("subprocess.run") as run:
            from pl_adapter.version_guard import DEFAULT_LOCK_PATH
            run.return_value.stdout = json.loads(DEFAULT_LOCK_PATH.read_bytes())["stock_git_commit"].encode()
            launcher = self.root / "bin" / "lean"
            launcher.parent.mkdir()
            launcher.touch()
            self.v = StockVerifier(launcher, self.root, self.root, receipts=self.store)
        self.v._validate_binary = Mock()
        self.v._compile = Mock(return_value=("pass", ""))
        self.front = Mock(extract_calls=0, dag_calls=0, cwd=self.root)
        self.flow = Dataflow(self.v, self.front)

    def verify(self, **kw):
        return self.v.verify(self.source, self.setup, **kw)

    def test_cold_warm_single_file_and_transitive_dependency_edit(self):
        first = self.verify()
        self.assertTrue(first.passed)
        self.assertEqual((first.evidence, first.receipt_status), ("fresh", "missing"))
        self.assertEqual(self.verify().evidence, "receipt")
        self.assertEqual(self.edges, 2)
        (self.root / "C.olean").write_bytes(b"D")
        self.assertEqual(self.verify().evidence, "receipt")
        self.source.write_bytes(self.original + b"-- edit")
        edit = self.verify()
        self.assertEqual(edit.evidence, "fresh")
        self.assertNotEqual(edit.key.source_sha256, first.key.source_sha256)
        self.assertEqual(self.edges, 2)
        dep = self.root / "A.olean"
        t = dep.stat()
        dep.write_bytes(b"Z")
        os.utime(dep, ns=(t.st_atime_ns, t.st_mtime_ns))
        changed = self.verify()
        self.assertNotEqual(changed.key.transitive_import_olean_closure_digest,
                            edit.key.transitive_import_olean_closure_digest)
        self.assertEqual(self.edges, 3)
        self.assertEqual(self.verify().evidence, "receipt")
        self.assertEqual(self.v._compile.call_count, 3)

    def test_candidate_must_use_original_generation(self):
        before = self.verify().key
        candidate = self.original + b"-- changed"
        (self.root / "A.olean").write_bytes(b"new")
        changed = self.verify(candidate=candidate, generation=before)
        self.assertEqual(changed.status, "unknown")
        self.assertIn("since original rejection", changed.detail)
        self.v.expected_setup_digest = "0" * 64
        self.assertEqual(self.verify().status, "unknown")

    def test_cross_process_import_memo_and_live_identity(self):
        first = self.verify()
        self.assertTrue(first.passed)

        def reload():
            self.store = ReceiptStore(self.root / "receipts", key=self.key)
            self.v.index = ImportIndex(self.root, [self.root], self.v.index.request)
            self.v.receipts = self.store
            self.store.restore_imports(self.v.index)

        reload()
        self.assertEqual((self.verify().evidence, self.edges), ("receipt", 2))
        dep = self.root / "A.olean"
        pre = dep.stat()
        dep.write_bytes(b"X")
        os.utime(dep, ns=(pre.st_atime_ns, pre.st_mtime_ns))
        reload()
        second = self.verify()
        self.assertEqual((second.evidence, self.edges), ("fresh", 3))
        self.assertNotEqual(first.key, second.key)
        memo = self.store.directory / ".imports-v1"
        memo.write_bytes(b"-" * 32 + memo.read_bytes()[32:])
        reload()
        self.assertEqual((self.verify().evidence, self.edges), ("receipt", 5))
        self.key = secrets.token_bytes(32)
        reload()
        self.assertFalse(self.v.index.edges)
        self.assertEqual((self.verify().evidence, self.edges), ("fresh", 7))

    def test_heartbeat_advisory(self):
        good = dict(format=1, module="M", traceHash="1234",
                    decls=[dict(name="a", start=1, end=2, used=1, max=12, line=5)])
        self.assertEqual(hb.validated_record(good, "M", "1234")["decls"][0]["col"], 0)
        self.assertNotIn("col", good["decls"][0])
        self.assertIsNone(hb.validated_record(good, "M", "0000"))
        self.assertIsNone(hb.validated_record(good, "N"))
        bad = dict(good, decls=[dict(good["decls"][0], used=0)])
        self.assertIsNone(hb.validated_record(bad, "M"))
        self.assertIsNone(hb.validated_record(dict(status="clean"), "M"))

    def test_setup_args_plugin_side_inputs_and_split_parts(self):
        key = self.verify().key
        self.assertNotEqual(key, self.verify(lean_args=("-DautoImplicit=false",)).key)
        self.assertNotEqual(key, self.verify(weak_lean_args=("-DautoImplicit=false",)).key)
        self.assertEqual(self.verify(lean_args=("--version",)).status, "unknown")
        p = self.root / "plugin.so"
        p.write_bytes(b"P")
        setup(self.root, "Root", plugins=[dict(path=str(p))], options={"autoImplicit": False})
        key2 = self.verify().key
        self.assertNotEqual(key, key2)
        p.write_bytes(b"Q")
        self.assertNotEqual(key2, self.verify().key)
        for ext in (".olean.server", ".olean.private", ".ir.sig", ".ir"):
            (self.root / ("A" + ext)).write_bytes(ext.encode())
        key3 = self.verify().key
        (self.root / "A.ir").write_bytes(b"different code")
        self.assertNotEqual(key3, self.verify().key)
        (self.root / "A.olean").unlink()
        self.assertEqual(self.verify().status, "unknown")

    def test_authenticated_exact_tuple_cannot_be_rekeyed(self):
        first = self.verify()
        raw = self.store.path(first.key).read_bytes()
        for name, value in asdict(first.key).items():
            other = replace(first.key, **{name: ("a" if value[0] != "a" else "b") + value[1:]})
            other_path = self.store.path(other)
            forgery = json.loads(raw)
            forgery["payload"]["inputs"] = asdict(other)
            forgery["hmac_sha256"] = digest(forgery["payload"])
            other_path.write_bytes(canonical(forgery))
            self.assertEqual(self.store.lookup(other), "invalid")
        self.assertEqual(ReceiptStore(self.store.directory, key=self.key).lookup(first.key), "hit")
        self.assertEqual(ReceiptStore(self.store.directory, key=secrets.token_bytes(32)).lookup(first.key),
                         "invalid")
        with self.assertRaises(ValueError):
            ReceiptStore(self.store.directory)

    def test_earlier_search_root_shadow_and_explicit_setup_override(self):
        earlier = self.root / "first"
        earlier.mkdir()
        self.v.index.search = (earlier, self.root)
        original = self.verify()
        (earlier / "A.olean").write_bytes(b"new import")
        shadowed = self.verify()
        self.assertNotEqual(original.key.transitive_import_olean_closure_digest,
                            shadowed.key.transitive_import_olean_closure_digest)
        setup(self.root, "Root", importArts={"A": [["A.olean"]]})
        overridden = self.verify()
        self.assertEqual(original.key.transitive_import_olean_closure_digest,
                         overridden.key.transitive_import_olean_closure_digest)
        self.assertNotEqual(original.key, overridden.key)
        (earlier / "A.olean").write_bytes(b"outside the closure")
        self.assertEqual(self.verify().evidence, "receipt")

    def test_exit_zero_without_object_or_with_errors_is_not_evidence(self):
        for stdout in (b"", b'{"severity":"error","data":"error"}'):
            def fake_run(cmd, **_):
                if stdout:
                    Path(cmd[cmd.index("-o") + 1]).write_bytes(b"object")
                return subprocess.CompletedProcess(cmd, 0, stdout, b"")

            with patch("subprocess.run", side_effect=fake_run):
                state, _ = StockVerifier._compile(self.v, self.source, self.setup, (), None)
                self.assertEqual(state, "unknown")

    def test_tampered_receipts_and_legacy_labels_always_require_fresh_verification(self):
        key = self.verify().key
        path = self.store.path(key)
        raw = path.read_bytes()
        for forged, reason in [(b'{"status":"already_clean"}', "legacy_rejected"),
                               (b'{"label":"clean"}', "legacy_rejected"),
                               (raw.replace(b'"pass"', b'"fail"'), "invalid"),
                               (raw[:-1] + b',"payload":null}', "invalid"),
                               (raw[:17], "invalid"), (b'{"passed":true}', "invalid")]:
            path.write_bytes(forged)
            self.v._compile.reset_mock()
            self.v._compile.return_value = "fail", "error"
            result = self.verify()
            self.assertEqual((result.status, result.receipt_status), ("fail", reason))
            self.v._compile.assert_called_once()
            self.assertFalse(result.passed)
            self.assertEqual(self.store.lookup(key), reason)

    def test_race_blocks_publication_and_warm_hit(self):
        def race(*_):
            (self.root / "A.olean").write_bytes(b"race")
            return "pass", ""
        self.v._compile.side_effect = race
        self.assertEqual(self.verify().status, "unknown")
        self.assertFalse(self.store.directory.exists())
        self.v._compile.side_effect = None
        self.assertTrue(self.verify().passed)
        with patch.object(self.store, "lookup", side_effect=lambda _: (self.source.write_bytes(b""), "hit")[1]):
            self.assertEqual(self.verify().status, "unknown")

    def test_zero_work_pass_through_and_nanoda_only_divergences(self):
        mod = replace(self.module, nanoda="fail")
        for expected in ("fresh", "receipt"):
            result = self.flow.process(mod, decls=["goal"])
            self.assertEqual(result.output, self.original)
            self.assertEqual(result.report["attempts"][0]["evidence"], expected)
            self.assertEqual(result.report["tier"], 0)
            self.assertFalse(result.report["failed"])
            for field in ("bytes_changed", "rewrites", "extract_calls", "dag_calls"):
                self.assertEqual(result.report[field], 0)
            self.assertEqual(result.report["nanoda_only_divergences"][0]["module"], "Root")
        self.front.extract.assert_not_called()
        self.front.export_dag.assert_not_called()
        self.front.verify_edit.assert_not_called()
        self.assertEqual(self.source.read_bytes(), self.original)

    def test_unknown_verification_never_becomes_an_implicit_success(self):
        self.v._compile.side_effect = subprocess.TimeoutExpired("lean", 1)
        result = self.flow.process(replace(self.module, nanoda="fail"))
        self.assertEqual(result.report["status"], "stock_unknown")
        self.assertTrue(result.report["failed"])
        self.assertEqual(result.report["nanoda_only_divergences"], [])
        self.assertEqual(result.output, self.original)
        self.front.extract.assert_not_called()
        self.assertFalse(self.store.directory.exists())


def explicit(data, local="", deep=False):
    begin, end = data.index(b"by"), len(data.rstrip())
    return dict(format="pl-explicit-ir/1", source_sha256=sha256_bytes(data),
                declarations=[dict(name="goal", kind="theorem", decl_span=[data.index(b"theorem"), end],
                                   proof_span=[begin, end], is_by_tactic=True, hb_used=15000, hb_max=200000,
                                   needs_compression=deep, local_hb=local)])


class RoutingTests(Workspace):
    def setUp(self):
        super().setUp()
        self.front = Mock(extract_calls=0, dag_calls=0, cwd=self.root)
        self.front.verify_edit.return_value = True, [], 0
        self.stock = Mock(cwd=self.root, calls=0)
        self.key0 = StockKey(sha256_bytes(self.original), "a"*40, "b"*64, "c"*64)
        self.stock.verify.return_value = Verdict("fail", "fresh", "missing", self.key0)
        self.flow = Dataflow(self.stock, self.front)

    def test_tier1_local_goal_requires_both_changed_file_gates(self):
        data = self.original
        proposal = data.replace(b"by trivial", b"True.intro")
        self.front.extract.return_value = explicit(data, local="True.intro")
        self.stock.verify.side_effect = [Verdict("fail", "fresh", "missing", self.key0),
                                         Verdict("pass", "fresh", "missing",
                                                 replace(self.key0, source_sha256=sha256_bytes(proposal)))]
        result = self.flow.process(self.module)
        self.assertEqual(result.output, proposal, result.report)
        self.assertEqual(result.report["tier"], 1)
        self.assertEqual(result.report["metrics"]["per_declaration"][0]["rule_ids"], ["RULE-HB-001"])
        self.assertEqual(self.stock.verify.call_args.kwargs["candidate"], proposal)
        self.front.verify_edit.assert_called_once()
        self.front.export_dag.assert_not_called()
        self.assertEqual(self.source.read_bytes(), self.original)

    def test_no_export_for_shallow_or_unsupported_local_failures(self):
        self.front.extract.return_value = explicit(self.original)
        result = self.flow.process(self.module)
        self.assertTrue(result.report["failed"])
        self.assertEqual(result.report["status"], "stock_fail")
        self.front.export_dag.assert_not_called()

    def test_failed_stock_repair_stays_failed_and_retains_original_bytes(self):
        self.front.extract.return_value = explicit(self.original, local="True.intro")
        result = self.flow.process(replace(self.module, nanoda="fail"))
        self.assertEqual(self.stock.verify.call_count, 2)
        self.assertEqual(result.report["status"], "stock_fail")
        self.assertTrue(result.report["failed"])
        self.assertEqual(result.report["nanoda_only_divergences"], [])
        self.assertEqual(result.output, self.original)
        self.front.export_dag.assert_not_called()

    def test_unlocalized_failure_does_not_export(self):
        self.front.extract.return_value = explicit(self.original, deep=True)
        self.assertTrue(self.flow.process(self.module).report["failed"])
        self.front.export_dag.assert_not_called()

    def test_deep_only_and_forced_diagnostic(self):
        self.stock.diagnostics = [dict(pos=dict(line=3, column=0), data="error")]
        e = explicit(self.original, deep=True)
        self.assertEqual(select_declarations(self.original, e), ["goal"])
        self.front.extract.return_value = e
        self.front.export_dag.return_value = dict(format="pl-dag-ir/1", declarations=[],
                                                 source_sha256=sha256_bytes(self.original))
        result = self.flow.process(self.module)
        self.assertEqual(result.report["tier"], 2)
        self.assertTrue(result.report["failed"])
        self.front.export_dag.assert_called_once_with(self.original, ["goal"])
        self.stock.reset_mock()
        forced = self.flow.process(self.module, force_export_dag=True)
        self.front.export_dag.assert_called_with(self.original, force_export_dag=True)
        self.stock.verify.assert_not_called()
        self.assertEqual(forced.report["status"], "diagnostic_export")
        self.assertEqual(forced.output, self.original)

    def test_rebase_after_local_edit(self):
        raw = "-- λ\r\ntheorem a : True := by trivial\r\ntheorem b : True := by trivial\r\n".encode()
        first, second = raw.index(b"theorem"), raw.rindex(b"theorem")
        start = raw.index(b"by trivial")
        stop = start + 10
        decls = [dict(name="a", decl_span=[first, stop], proof_span=[start, stop]),
                 dict(name="b", decl_span=[second, len(raw)], proof_span=[raw.rindex(b"by"), len(raw)])]
        replacement = b"by\r\n  exact True.intro"
        metrics = dict(per_declaration=[dict(chosen_pass="explicitizer", proof_span=[start, stop],
                       orig_proof_bytes=10, adapted_proof_bytes=len(replacement))])
        edited = raw[:start] + replacement + raw[stop:]
        errors = [dict(pos=dict(line=4, column=22))]
        self.assertEqual(_diagnostic_sites(edited, dict(declarations=decls), errors, metrics)[0], ["b"])

@unittest.skipUnless(os.getenv("A3_STOCK_LEAN") and os.getenv("A3_PAPERLEAN"),
                     "set A3_STOCK_LEAN and A3_PAPERLEAN for the installed pair")
class LiveIntegration(Workspace):
    def test_independent_stock_and_batch_worker(self):
        stock = Path(os.environ["A3_STOCK_LEAN"])
        paper = Path(os.environ["A3_PAPERLEAN"])
        with self.assertRaisesRegex(ValueError, "fingerprint"):
            StockVerifier(paper, self.root, self.root)
        env = dict(os.environ, LEAN_PATH=str(self.root))
        with StockVerifier(stock, self.root, self.root, receipts=self.store, lean_path=[self.root]) as v, \
             BatchFrontend(paper, self.root, self.root, env) as w:
            def compile_dep(name, text):
                src = self.root / f"{name}.lean"
                src.write_text(text)
                subprocess.run([stock, "--setup", setup(self.root, name), "-o", self.root / f"{name}.olean",
                                src], check=True, cwd=self.root, env=v.env, timeout=180)
            compile_dep("A", "def a : Nat := 1\n")
            compile_dep("B", "import A\ndef b := a\n")
            flow = Dataflow(v, w)
            mod = replace(self.module, nanoda="fail")
            first, second = flow.run_batch([mod, mod])
            self.assertEqual(first.report["status"], "stock_pass", first.report)
            self.assertEqual(second.report["attempts"][0]["evidence"], "receipt")
            self.assertEqual((v.calls, w.starts), (1, 0))
            self.assertEqual(second.output, self.original)
            self.assertTrue(second.report["nanoda_only_divergences"])
            self.source.write_bytes(self.original + b"-- edit\n")
            self.assertEqual(flow.process(mod).report["stock_calls"], 1)
            compile_dep("A", "def a : Nat := 2\n")
            third = flow.process(mod)
            self.assertEqual(third.report["stock_calls"], 1, third.report)
            self.assertEqual(third.report["status"], "stock_pass", third.report)
            self.assertEqual(flow.process(mod).report["stock_calls"], 0)
            bad = b"theorem bad : False := by trivial\n"
            self.assertEqual(v.verify(self.source, self.setup, candidate=bad).status, "fail")
            self.assertEqual(v.verify(self.source, self.setup, candidate=b"theorem ok : True := True.intro\n").status, "pass")
            # Independent PaperLean inputs, Unicode and CRLF with two commands.
            data = "-- π\r\ntheorem goal : True := by trivial\r\ntheorem nextGoal : True := by exact goal\r\n".encode()
            self.source.write_bytes(data)
            e = w.extract(self.source, self.setup, data, heartbeat_decls=["goal"])
            self.assertEqual(e["declarations"][0]["local_hb"], "True.intro")
            s, t = e["declarations"][0]["proof_span"]
            self.assertEqual(data[s:t], b"by trivial")
            other = self.root / "Other.lean"
            other.write_bytes(data)
            w.extract(other, setup(self.root, "Other"), data)
            self.assertEqual((w.starts, w.import_hits), (1, 1))
            self.assertEqual([d["name"] for d in w.export_dag(data, ["goal"])["declarations"]], ["goal"])
            self.assertEqual(len(w.export_dag(data, force_export_dag=True)["declarations"]), 2)
            with self.assertRaises(ValueError):
                w.export_dag(data)
            with self.assertRaises((ValueError, RuntimeError)):
                w.export_dag(data, ["missing"])
            recheck = w.recheck(data, data.replace(b"by exact goal", b"goal"))
            self.assertEqual(recheck["reusedCommands"], 1)
            self.assertFalse(recheck["diagnostics"])
            errors = w.recheck(data, data.replace(b"by exact goal", b"False.intro"))
            self.assertTrue(any(d["severity"] == "error" for d in errors["diagnostics"]))
            passed, errors, _ = w.verify_edit(other, self.root / "Other.setup.json", data,
                                              data.replace(b"by exact goal", b"goal"), ())
            self.assertTrue(passed, errors)
            self.assertEqual(other.read_bytes(), data)
            with self.assertRaisesRegex(RuntimeError, "extraction failed"):
                w.extract(self.source, self.setup, bad)
            with self.assertRaises(ValueError):
                w.export_dag(data, ["goal"])
            self.assertEqual((w.starts, w.extract_calls), (1, 3))


if __name__ == "__main__":
    unittest.main()
