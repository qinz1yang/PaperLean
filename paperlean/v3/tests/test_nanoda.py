"""Input validation and binding of advisory nanoda reports."""
from dataclasses import asdict
from pathlib import Path
import secrets
import tempfile
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from pl_adapter.nanoda import report, validate_request
from pl_adapter.receipt_trust import ReceiptStore, StockKey, canonical

PRE, POST = "a" * 64, "b" * 64


class NanodaTests(unittest.TestCase):
    def test_modes(self):
        self.assertEqual(validate_request({}), "off")
        self.assertEqual(validate_request(dict(check_nanoda=True)), "auto_repair")
        for mode in ("off", "auto_repair", "report_only"):
            self.assertEqual(validate_request(dict(nanoda_mode=mode)), mode)
            with self.assertRaises(ValueError):
                validate_request(dict(nanoda_mode=mode, check_nanoda=(mode == "off")))
        for mode in (None, False, "auto", "true"):
            with self.assertRaises(ValueError):
                validate_request(dict(nanoda_mode=mode))

    def test_signed_dual_receipts_require_exact_live_inputs(self):
        with tempfile.TemporaryDirectory() as folder:
            secret = secrets.token_bytes(32)
            path = Path(folder)
            store = ReceiptStore(path, key=secret)
            key = StockKey(PRE, "c" * 40, POST, PRE)
            inputs = dict(asdict(key), nanoda_sha256=PRE, leanexport_sha256=POST)
            store._publish_pass(key)
            self.assertIsNone(store.lookup_dual(inputs))
            check = dict(source_sha256=PRE, export_sha256=POST, roots=2, num_threads=2,
                         stack_bytes=16 << 20, returncode=0, verdict="pass")
            for edit in (dict(source_sha256=POST), dict(verdict="fail"), dict(returncode=134),
                         dict(stack_bytes=32 << 20), dict(num_threads=1)):
                with self.assertRaises(ValueError):
                    store._publish_dual(inputs, check | edit)
            receipt = store._publish_dual(inputs, check)
            self.assertEqual(ReceiptStore(path, key=secret).lookup_dual(inputs), receipt)
            self.assertIsNone(ReceiptStore(path, key=secrets.token_bytes(32)).lookup_dual(inputs))
            for field, value in inputs.items():
                self.assertIsNone(store.lookup_dual(inputs | {field: "d" * len(value)}))
            dual, = [p for p in path.glob("*.json") if p != store.path(key)]
            receipt["payload"]["nanoda_check"]["export_sha256"] = PRE
            dual.write_bytes(canonical(receipt))
            self.assertIsNone(store.lookup_dual(inputs))
            self.assertEqual(store.lookup(key), "hit")

    def test_invalid_controls(self):
        validate_request({})
        validate_request(dict(check_nanoda=True, nanoda_results={PRE: "pass", POST: "fail"}))
        for value in [1, "false", None, []]:
            with self.assertRaises(ValueError):
                validate_request(dict(check_nanoda=value))
        for value in [None, [], {"stale": "fail"}, {PRE.upper(): "pass"}, {POST: 0}]:
            with self.assertRaises(ValueError):
                validate_request(dict(nanoda_results=value))

    def test_stale_verdict(self):
        with self.assertRaises(ValueError):
            report(dict(nanoda_results={PRE: "fail"}), "Test", POST, POST, {})
        with self.assertRaises(ValueError):
            report(dict(check_nanoda=True), "Test", PRE, POST, dict(source_sha256=PRE, verdict="fail"))

    def test_preimage_verdict_does_not_transfer_to_repair(self):
        req = dict(nanoda="fail", nanoda_results={PRE: "fail"})
        self.assertEqual(report(req, "Test", PRE, POST, {}), {})
        self.assertEqual(report(req, "Test", PRE, PRE, {})["nanoda_only_divergences"],
                         [dict(module="Test", source_sha256=PRE)])

    def test_combined_signals_for_verified_bytes(self):
        for supplied in ("pass", "fail"):
            for actual in ("pass", "fail"):
                check = dict(source_sha256=POST, verdict=actual)
                req = dict(check_nanoda=True, nanoda_results={POST: supplied})
                row = report(req, "Test", PRE, POST, check)
                self.assertEqual(row["nanoda_check"], check)
                expected = [dict(module="Test", source_sha256=POST)] if "fail" in (supplied, actual) else []
                self.assertEqual(row.get("nanoda_only_divergences", []), expected)


if __name__ == "__main__":
    unittest.main()
