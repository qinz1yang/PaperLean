"""Exercise both declaration baselines on compiled Lean objects."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from pl_adapter.decl_check import verify_declarations


def run(binary: Path, work: Path) -> None:
    def compile_object(label: str, text: str) -> Path:
        source = work / "Input.lean"
        source.write_text(text + "\n")
        target = work / (label + ".olean")
        subprocess.run([binary, source, "-o", target], cwd=work, check=True, timeout=60)
        return target

    theorem = "theorem identityEq.{u} (x : Sort u) : x = x := rfl"
    original = compile_object("original", theorem)
    different = compile_object("different", theorem.replace("x = x := rfl", "True := True.intro"))
    strict = verify_declarations(binary, original, original, original)
    assert strict == dict(theorems=1, types_unchanged=True, added_axioms=0, added_sorry_ax=0)
    worker = verify_declarations(binary, original, different, different, worker_baseline=True)
    assert worker == dict(theorems=1, worker_baseline=True, added_axioms=0, added_sorry_ax=0)

    local = compile_object("local", theorem + "\nprivate theorem hidden : True := True.intro"
                                     "\nunsafe def skipMe : Nat := 0")
    roots = json.loads(subprocess.check_output(
        [binary.with_name("pl-verify-decls"), "--export-roots", local], timeout=60))
    assert "identityEq" in roots and any(name.endswith(".hidden") for name in roots)
    assert "skipMe" not in roots and "True.intro" not in roots

    def reject(candidate: Path, reason: str, *, worker_baseline: bool) -> None:
        for paper, stock in ((candidate, original), (original, candidate)):
            try:
                verify_declarations(binary, original, paper, stock, worker_baseline=worker_baseline)
            except RuntimeError as exc:
                assert reason in str(exc), str(exc)
            else:
                raise AssertionError(f"accepted {candidate} in place of {original}")

    reject(different, "changed theorem type", worker_baseline=False)
    for name, text, reason in [
        ("level", theorem.replace("u", "v"), "changed theorem type"),
        ("rename", theorem.replace("identityEq", "other"), "unexpected theorem"),
        ("missing", "def n := 1", "expected 1 named theorems"),
        ("axiom", theorem + "\naxiom extra : True", "added axiom"),
        ("proof", theorem.replace("rfl", "by sorry"), "added sorryAx"),
        ("module", "module\npublic " + theorem, "changed module mode"),
    ]:
        obj = compile_object(name, text)
        for worker_baseline in (False, True):
            reject(obj, reason, worker_baseline=worker_baseline)
    print("Declaration checks passed on both repaired objects and both baselines")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        run(Path(sys.argv[1]).resolve(strict=True) / "bin/lean", Path(tmp))
