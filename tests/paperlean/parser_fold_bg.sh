# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Tests background parser-extension folding (`Lean.PaperLean.Import.startInitDependentFolds`):
# verifies `PAPERLEAN_PARSER_FOLD=late` vs `0` byte identity, `PAPERLEAN_IMPORT_CHECK_FOLDS=1`
# exactness check, and `PAPERLEAN_IMPORT_CHECK_FAULT=parser` negative control.

cd "$TMP_DIR"
mkdir -p mod out0 out_late out_chk out_fault
cat > mod/SyntaxDef.lean <<'EOF'
syntax "pl_twice " term : term
macro_rules
  | `(pl_twice $x) => `($x + $x)
EOF

cat > mod/UseSyntax.lean <<'EOF'
import SyntaxDef
def v : Nat := pl_twice 21
theorem v_eq : v = 42 := rfl
EOF

lean -R mod -o mod/SyntaxDef.olean mod/SyntaxDef.lean || fail "compile SyntaxDef"

LEAN_PATH="mod:${LEAN_PATH:-}" PAPERLEAN_PARSER_FOLD=0 \
  lean -R mod -o out0/UseSyntax.olean -i out0/UseSyntax.ilean -c out0/UseSyntax.c mod/UseSyntax.lean || fail "UseSyntax fold=0"
LEAN_PATH="mod:${LEAN_PATH:-}" PAPERLEAN_PARSER_FOLD=late \
  lean -R mod -o out_late/UseSyntax.olean -i out_late/UseSyntax.ilean -c out_late/UseSyntax.c mod/UseSyntax.lean || fail "UseSyntax fold=late"

for ext in olean ilean c; do
  cmp -s "out0/UseSyntax.$ext" "out_late/UseSyntax.$ext" || fail "UseSyntax.$ext differs between fold=0 and fold=late"
done

LEAN_PATH="mod:${LEAN_PATH:-}" PAPERLEAN_PARSER_FOLD=late PAPERLEAN_IMPORT_CHECK_FOLDS=1 \
  lean -R mod -o out_chk/UseSyntax.olean mod/UseSyntax.lean || fail "PAPERLEAN_IMPORT_CHECK_FOLDS=1 failed"

if LEAN_PATH="mod:${LEAN_PATH:-}" PAPERLEAN_PARSER_FOLD=late PAPERLEAN_IMPORT_CHECK_FOLDS=1 PAPERLEAN_IMPORT_CHECK_FAULT=parser \
  lean -R mod -o out_fault/UseSyntax.olean mod/UseSyntax.lean > fault.out 2>&1; then
  fail "PAPERLEAN_IMPORT_CHECK_FAULT=parser unexpectedly passed"
fi
grep -q "parserExtension" fault.out || fail "fault output did not mention parserExtension: $(cat fault.out)"
