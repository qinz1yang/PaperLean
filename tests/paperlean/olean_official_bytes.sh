# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Tests that PaperLean's `lean` lays out the objects of the `.olean` files it writes (and of a module's `.olean.server`,
# `.olean.private`, `.ir.sig`, `.ir`) as official Lean v4.36.0 does: each file, read and written again by official
# Lean's writer (`saveModuleDataParts`, as `writeModule`), is the same file byte for byte. Lake's artifact cache relies
# on it: `leantar` packs and unpacks a module's artifacts in official Lean's object order, and a restored file whose
# bytes changed has another hash than its trace recorded, so every dependent is rebuilt (upstream's
# `tests/lake/tests/ltarStable`, issue #13996). PaperLean's writer once laid out an array's elements contiguously for
# import locality (`compact.cpp`), which made every file differ. And that the files of a `module` whose content is
# official Lean's are official Lean's files, byte for byte. (The content of a file may differ where PaperLean compiles
# code otherwise, e.g. with its compiled `Int` hash, `Hashable.intWordImpl`, in the IR that `Arr.olean` holds; and
# bignums above 2^63 that are equal but separate objects are stored once.)
OFFICIAL=${OFFICIAL_LEAN_TOOLCHAIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0}
[ -x "$OFFICIAL/bin/lean" ] || fail "official Lean v4.36.0 is not at $OFFICIAL (set OFFICIAL_LEAN_TOOLCHAIN to where it is)"
TOP="$(cd "$TMP_DIR" && pwd -P)"
mkdir -p "$TOP/pl" "$TOP/off" "$TOP/re"
cd "$TOP"
# many constants (arrays of `ModuleData`), structures, an inductive, instances, theorems, a namespace, strings
{ echo 'namespace Arr'
  for i in $(seq 1 40); do
    echo "def f$i (n : Nat) : Nat := n * $i + \"s$i\".length"
    echo "theorem f${i}_zero : f$i 0 = \"s$i\".length := by simp [f$i]"
  done
  echo 'inductive Color | red | green | blue | rgb (r g b : Nat) deriving Repr, DecidableEq, Inhabited'
  echo 'structure Pt where (x y : Int) (tag : String := "pt") deriving Repr, BEq, Hashable'
  echo 'instance : Add Pt := ⟨fun a b => ⟨a.x + b.x, a.y + b.y, a.tag⟩⟩'
  echo 'def table : Array (Nat × String) := #[(1, "one"), (2, "two"), (3, "three")]'
  echo 'end Arr'; } > Arr.lean
# a `module`: its three parts and its IR
cat > Mod.lean <<'EOF'
module
public structure Box (α : Type) where
  val : α
  size : Nat := 0
@[expose] public def Box.map (f : α → β) (b : Box α) : Box β := ⟨f b.val, b.size⟩
public def secret (n : Nat) : Nat := n + 7
def hidden (n : Nat) : Nat := secret n * 2
public theorem secret_pos (n : Nat) : 0 < secret n := by simp [secret]
public instance : Inhabited (Box Nat) := ⟨⟨0, 0⟩⟩
public def names : List String := ["a", "b", "c"].map (· ++ "!")
EOF
# official Lean's writer, on what official Lean reads from a file (its parts, as `writeModule` wrote them)
cat > Resave.lean <<'EOF'
import Lean.Environment
open Lean
def suffixed (f : System.FilePath) (s : String) : System.FilePath := ⟨f.toString ++ s⟩
def main (args : List String) : IO Unit := do
  let [m, src, dst] := args | throw <| IO.userError "usage: <module> <source .olean> <destination .olean>"
  let src : System.FilePath := src
  let dst : System.FilePath := dst
  let (d, _) ← readModuleData src
  if d.isModule then
    let sfx := #["", ".server", ".private"]
    let parts ← readModuleDataParts (sfx.map (suffixed src ·))
    saveModuleDataParts m.toName ((sfx.map (suffixed dst ·)).zip (parts.map (·.1)))
    let #[(sig, _), (ir, _)] ← readModuleDataParts #[src.withExtension "ir.sig", src.withExtension "ir"]
      | throw <| IO.userError "no IR parts"
    saveModuleDataParts (m.toName ++ `ir) #[(dst.withExtension "ir.sig", sig), (dst.withExtension "ir", ir)]
  else
    saveModuleData dst m.toName d
EOF
for f in Arr Mod; do
  run lean -o "$TOP/pl/$f.olean" -i "$TOP/pl/$f.ilean" $f.lean
  run "$OFFICIAL/bin/lean" -o "$TOP/off/$f.olean" -i "$TOP/off/$f.ilean" $f.lean
  run "$OFFICIAL/bin/lean" --run Resave.lean $f "$TOP/pl/$f.olean" "$TOP/re/$f.olean"
done
[ -e "$TOP/off/Mod.olean.private" ] && [ -e "$TOP/off/Mod.ir" ] || fail "Mod.lean does not test what it should: $(ls "$TOP/off")"
[ "$(cd "$TOP/pl" && ls | sort)" = "$(cd "$TOP/off" && ls | sort)" ] ||
  fail "PaperLean and official Lean wrote other files: $(cd "$TOP/pl" && ls | sort | tr '\n' ' ') / $(cd "$TOP/off" && ls | sort | tr '\n' ' ')"
n=0
for p in "$TOP"/pl/*; do
  b=$(basename "$p")
  case $b in *.olean|*.olean.server|*.olean.private|*.ir|*.ir.sig) ;; *) continue ;; esac
  [ -e "$TOP/re/$b" ] || fail "official Lean's writer did not write $b again"
  cmp "$p" "$TOP/re/$b" ||
    fail "$b is not laid out as official Lean v4.36.0 lays it out ($(cmp -l "$p" "$TOP/re/$b" 2>/dev/null | wc -l) bytes differ)"
  n=$((n + 1))
done
# (Arr.olean; Mod.olean, .olean.server, .olean.private, .ir.sig, .ir: a non-module file writes no IR files)
[ "$n" = 6 ] || fail "$n files compared, not 6"
# Under PAPERLEAN_EXACT=1 (Phase 16 auxiliary-name caches off), the module's 5 files are official Lean's byte for byte.
mkdir -p "$TOP/pl_exact"
run env PAPERLEAN_EXACT=1 lean -o "$TOP/pl_exact/Mod.olean" -i "$TOP/pl_exact/Mod.ilean" Mod.lean
for x in olean olean.server olean.private ir.sig ir; do
  cmp "$TOP/pl_exact/Mod.$x" "$TOP/off/Mod.$x" || fail "Mod.$x differs from official Lean v4.36.0's under PAPERLEAN_EXACT=1"
done
echo "olean_official_bytes: $n files laid out as official Lean v4.36.0 lays them out; exact-mode module's 5 files are official Lean's"
