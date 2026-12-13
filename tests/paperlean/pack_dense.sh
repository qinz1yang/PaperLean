# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Tests the dense copies that a pack records for import (`pack_header::dense_*`, `pack_part::dense_*`,
# `pack_edge::name_copy`, `pack_ext_entry::entries_copy`): a pack of `Init` records them, the fast
# import uses the pack, its results are those of the legacy import (`PAPERLEAN_IMPORT=check` compares
# the maps and module graph), and the dense copies are inside the recorded area.

LIB="$(lean --print-libdir)"
ROOT="$TMP_DIR/lib"
# A private copy of `Init`: packs record the identity of their files.
(cd "$LIB" && find Init Init.* -type f ! -name '*.hash' \( -name '*.olean*' -o -name '*.ir' -o -name '*.ir.sig' \)) |
  while read -r f; do
    mkdir -p "$ROOT/$(dirname "$f")"
    cp "$LIB/$f" "$ROOT/$f"
  done

cat > "$TMP_DIR/pack.lean" <<'EOF'
import Lean.PaperLean.OLeanPack
def main (args : List String) : IO Unit := do
  let baseAddr : USize := match args[2]? with
    | some s => s.toNat!.toUSize
    | none => 0x200000000000
  let n ← Lean.PaperLean.OLeanPack.create #[args[1]!] args[0]! (baseAddr := baseAddr)
  IO.println s!"packed: {decide (n > 0)}"
EOF
capture lean --run "$TMP_DIR/pack.lean" "$TMP_DIR/init.paperlean" "$ROOT"
check_out_contains "packed: true"

cat > "$TMP_DIR/header.lean" <<'EOF'
import Lean.PaperLean.OLeanPack
open Lean.PaperLean
def word (b : ByteArray) (off : Nat) : UInt64 := Id.run do
  let mut w : UInt64 := 0
  for i in [0:8] do
    w := w ||| (b[off + i]!.toUInt64 <<< (8 * i).toUInt64)
  return w
def main (args : List String) : IO Unit := do
  let b ← (← IO.FS.Handle.mk args[0]! .read).read 424
  let format := (word b 152) >>> 32   -- `olean_flags`, then `format`
  let numEntries := word b 184
  let rootsOff := word b 328
  let namesOff := word b 336
  let entriesOff := word b 176
  let denseOff := word b 408
  let denseSize := word b 416
  IO.println s!"format: {format}"
  IO.println s!"dense area: {decide (denseSize > 0)} {decide (denseOff >= namesOff)} {decide (denseOff + denseSize <= entriesOff)}"
  IO.println s!"entries: {decide (numEntries > 0 ∧ rootsOff > 4096)}"
EOF
capture lean --run "$TMP_DIR/header.lean" "$TMP_DIR/init.paperlean"
check_out_contains "format: 9"
check_out_contains "dense area: true true true"
check_out_contains "entries: true"

cat > "$TMP_DIR/test.lean" <<'EOF'
import Init
#check @Nat.add_comm
#eval (List.range 100).foldl (· + ·) 0
theorem t (xs : List Nat) : (xs ++ []).length = xs.length := by simp
#print axioms t
EOF
capture env LEAN_PATH="$ROOT" lean "$TMP_DIR/test.lean"
cp "$CAPTURED.out.produced" "$TMP_DIR/plain.out"
capture env LEAN_PATH="$ROOT" LEAN_OLEAN_PACK="$TMP_DIR/init.paperlean" PAPERLEAN_IMPORT_TIMING=1 lean "$TMP_DIR/test.lean"
check_out_contains "paperlean-timing modules.fast"
grep -v "^paperlean-" "$CAPTURED.out.produced" > "$TMP_DIR/packed.out"
$DIFF -- "$TMP_DIR/plain.out" "$TMP_DIR/packed.out" || fail "output differs when import reads the dense copies"
capture env LEAN_PATH="$ROOT" LEAN_OLEAN_PACK="$TMP_DIR/init.paperlean" PAPERLEAN_IMPORT=check lean "$TMP_DIR/test.lean"
check_out_contains "Nat.add_comm"
$DIFF -- "$TMP_DIR/plain.out" "$CAPTURED.out.produced" || fail "PAPERLEAN_IMPORT=check differs from the plain import"

# Cross-pack regression: two separate packs where PkgB imports PkgA (so PkgA's Name appears both as
# a dense-area `name_copy` in PkgB's pack and as an original region object in PkgA's pack).
# Previously `PAPERLEAN_IMPORT=check` failed with "pointer is already matched with a different object".
MP="$TMP_DIR/multipack"
mkdir -p "$MP/src/PkgA" "$MP/src/PkgB" "$MP/libA/PkgA" "$MP/libB/PkgB"
cat > "$MP/src/PkgA/Base.lean" <<'EOF'
def pkgAVal : Nat := 42
EOF
cat > "$MP/src/PkgA/Sub.lean" <<'EOF'
import PkgA.Base
def pkgASub : Nat := pkgAVal + 1
EOF
cat > "$MP/src/PkgB/Mid.lean" <<'EOF'
import PkgA.Base
import PkgA.Sub
def pkgBMid : Nat := pkgAVal + pkgASub
EOF
cat > "$MP/src/PkgB/Top.lean" <<'EOF'
import PkgA.Sub
import PkgB.Mid
def pkgBTop : Nat := pkgASub + pkgBMid
EOF
env LEAN_PATH="$MP/libA:$ROOT" lean -R "$MP/src" -o "$MP/libA/PkgA/Base.olean" "$MP/src/PkgA/Base.lean" || fail "build PkgA.Base"
env LEAN_PATH="$MP/libA:$ROOT" lean -R "$MP/src" -o "$MP/libA/PkgA/Sub.olean" "$MP/src/PkgA/Sub.lean" || fail "build PkgA.Sub"
env LEAN_PATH="$MP/libB:$MP/libA:$ROOT" lean -R "$MP/src" -o "$MP/libB/PkgB/Mid.olean" "$MP/src/PkgB/Mid.lean" || fail "build PkgB.Mid"
env LEAN_PATH="$MP/libB:$MP/libA:$ROOT" lean -R "$MP/src" -o "$MP/libB/PkgB/Top.olean" "$MP/src/PkgB/Top.lean" || fail "build PkgB.Top"
capture lean --run "$TMP_DIR/pack.lean" "$MP/a.paperlean" "$MP/libA" 36283883716608
check_out_contains "packed: true"
capture lean --run "$TMP_DIR/pack.lean" "$MP/b.paperlean" "$MP/libB" 37383395344384
check_out_contains "packed: true"
cat > "$MP/client.lean" <<'EOF'
import PkgA.Base
import PkgB.Top
#eval pkgAVal + pkgBTop
EOF
MULTI_LP="$MP/libB:$MP/libA:$ROOT"
MULTI_PACK="$MP/b.paperlean:$MP/a.paperlean:$TMP_DIR/init.paperlean"
capture env LEAN_PATH="$MULTI_LP" lean "$MP/client.lean"
cp "$CAPTURED.out.produced" "$MP/plain.out"
capture env LEAN_PATH="$MULTI_LP" LEAN_OLEAN_PACK="$MULTI_PACK" PAPERLEAN_IMPORT=check PAPERLEAN_IMPORT_TIMING=1 lean "$MP/client.lean"
check_out_contains "170"
check_out_contains "paperlean-timing modules.fast"
grep -v "^paperlean-" "$CAPTURED.out.produced" > "$MP/checked.out"
$DIFF -- "$MP/plain.out" "$MP/checked.out" || fail "multi-pack PAPERLEAN_IMPORT=check output differs"

# The dense copies do not make a changed file acceptable: the pack's own freshness check still
# reads the file's identity.
cp "$ROOT/Init/Core.olean" "$TMP_DIR/Core.olean"
rm "$ROOT/Init/Core.olean"
mv "$TMP_DIR/Core.olean" "$ROOT/Init/Core.olean"
capture env LEAN_PATH="$ROOT" LEAN_OLEAN_PACK="$TMP_DIR/init.paperlean" PAPERLEAN_IMPORT_TIMING=1 lean "$TMP_DIR/test.lean"
check_out_contains "paperlean-timing modules.fallback"
grep -v "^paperlean-" "$CAPTURED.out.produced" > "$TMP_DIR/changed.out"
$DIFF -- "$TMP_DIR/plain.out" "$TMP_DIR/changed.out" || fail "output differs after changing a packed file"
