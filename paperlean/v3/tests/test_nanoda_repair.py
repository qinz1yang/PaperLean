"""Projection factoring proposals, proof boundaries and replay checks."""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from pl_adapter import nanoda_repair as k4
from pl_adapter.ir import sha256_bytes


def hit(text: str, kind="direct", *, op="Library.build", facts=(), line=1):
    rows = text.splitlines()
    return dict(module="Example", decl="test", kind=kind, op=op, facts=list(facts),
                line=line, col=rows[0].index("test"), endLine=line + len(rows) - 1,
                endCol=len(rows[-1]), reason="risk")


def proposal(text, *hits):
    with patch.object(k4, "_scan", return_value=hits):
        return k4.repair(None, None, "Example", text.encode(), None, None)


class ProjectionTests(unittest.TestCase):
    def test_direct_preserves_type_and_surrounding_utf8(self):
        header = "-- αβ\r\ntheorem test (x : Nat := 0) : x = x :="
        proof = " by\r\n  exact congrArg (fun y => Library.build y) h"
        command = header.split("\r\n")[1] + proof
        suffix = "\r\n-- untouched\r\n"
        output, (edit,) = proposal(header + proof + suffix, hit(command, line=2))
        start, end = edit["proof_span_bytes"]
        self.assertEqual([start, end], [len(header.encode()), len((header + proof).encode())])
        self.assertEqual(edit["old_sha256"], sha256_bytes(proof.encode()))
        self.assertEqual(edit["rule"], "KRULE-1")
        self.assertEqual(output.decode(), header + " by\r\n  generalize @Library.build = portableOp\r\n"
                         "  as_aux_lemma =>\r\n    exact congrArg (fun y => portableOp y) h" + suffix)

    def test_alias_and_record_are_independent_source_ordered_edits(self):
        alias = "theorem test : f x = f y := by\n  unfold f\n  exact congrArg build h"
        field = "theorem test2 : a.key = b.key := by\n  rfl"
        output, edits = proposal(alias + "\n" + field, hit(field, "field", op="k", line=4),
                                 hit(alias, "delta"))
        self.assertEqual([e["rule"] for e in edits], ["KRULE-2", "KRULE-4"])
        self.assertIn(b"have portableLaw0 := Eq.refl (@f)", output)
        self.assertIn(b"conv at portableLaw0 => rhs; delta f", output)
        self.assertIn(b"rw [portableLaw0]", output)
        self.assertNotIn(b".eq_def", output)
        self.assertIn(b"exact Eq.trans (b := k) rfl rfl", output)
        self.assertNotIn(b"unfold f", output)

    def test_transport_uses_local_spellings(self):
        text = "theorem test : P x := by\n  rw [expand x]\n  exact A.cert x"
        facts = ["_private.Example.0.A.expand", "A.cert"]
        output, (edit,) = proposal(text, hit(text, "transport", facts=facts))
        self.assertEqual(edit["rule"], "KRULE-3")
        self.assertIn(b"have portableLaw0 := @expand\n  have portableLaw1 := @A.cert", output)
        self.assertIn("at portableLaw0 portableLaw1 ⊢".encode(), output)
        self.assertIn(b"rw [portableLaw0 x]\n    exact portableLaw1 x", output)

    def test_boundary_blocks_all_edits(self):
        text = "theorem test : True := by\n  exact build"
        with self.assertRaises(k4.KernelBoundary) as error:
            proposal(text, hit(text), hit(text, "boundary"))
        self.assertEqual(error.exception.entries[0]["code"], "KBOUNDARY-1")
        self.assertEqual(error.exception.entries[0]["decl"], "test")

    def test_unsupported_or_ambiguous(self):
        text = "theorem test : True := by\n  exact build"
        sites = [(), (hit(text), hit(text)), (hit(text, "field"),), (hit(text, "delta"),),
                 (hit(text, "transport", facts=["A.fact"]),), (dict(hit(text), line=0),)]
        for hits in sites:
            with self.subTest(hits=hits), self.assertRaisesRegex(k4.KernelBoundary, "KBOUNDARY-2"):
                proposal(text, *hits)
        for command in ["theorem test : True := by trivial",
                        "theorem test : True := by\n  exact portableOp",
                        "theorem test : let x := by\n  exact build"]:
            with self.subTest(command=command), self.assertRaisesRegex(k4.KernelBoundary, "KBOUNDARY-2"):
                proposal(command, hit(command))

    def test_replay_rejects_surviving_site(self):
        with patch.object(k4, "_scan", return_value=[]) as scan:
            k4.verify_repair(None, None, "Example", None, None)
            scan.return_value = [hit("theorem test : True := by\n  exact build")]
            with self.assertRaisesRegex(k4.KernelBoundary, "KBOUNDARY-3"):
                k4.verify_repair(None, None, "Example", None, None)


if __name__ == "__main__":
    unittest.main()
