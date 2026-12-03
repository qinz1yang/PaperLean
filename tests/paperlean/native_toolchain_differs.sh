# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Whether the native code of a toolchain library's module can do what interpreting it would not is decided from
# complete evidence bound to the files that the import has (`native_libs.cpp` `toolchain_module_differs`,
# `Lean.PaperLean.toolchainModuleVerdict`): the module's data must come from a pack whose copy of its files is
# unchanged and taken from the toolchain libraries' directory, with all of its `.olean` parts (for a `module` the
# `.olean.private` too, which holds its private declarations' attribute entries), whatever part the import holds;
# otherwise it is taken to differ. Same-name artifacts of another directory, a changed search path and a missing
# private sidecar are each exercised, in three processes with different packs.
cd "$TMP_DIR"
unset LEAN_OLEAN_PACK LEAN_IMPORT_IMAGE PAPERLEAN_NATIVE_LIBS PAPERLEAN_DATA
ROOT="$(pwd -P)"
mkdir -p src other-src tc other partial unpacked
cat > src/TcPure.lean <<'END'
module
public def tcPure : Nat := 1
END
cat > src/TcExt.lean <<'END'
module
@[extern "lean_paperlean_test_tc_ext"] private opaque tcExt : Nat → Nat
public def tcExtPub : Nat := 2
END
printf 'def tcPlain : Nat := 3\n' > src/TcPlain.lean
# a different module of the same name, with a private `@[extern]`
cat > other-src/TcPure.lean <<'END'
module
@[extern "lean_paperlean_test_tc_other"] private opaque tcOther : Nat → Nat
public def tcPure : Nat := 1
END
compile() {  # <source root> <module> <output dir>
  (cd "$1" && run lean -Dcompiler.postponeCompile=false -o "$3/$2.olean" -i "$3/$2.ilean" "$2.lean")
}
for m in TcPure TcExt TcPlain; do compile "$ROOT/src" $m "$ROOT/tc"; done
compile "$ROOT/other-src" TcPure "$ROOT/other"
for ext in olean olean.server olean.private ir.sig ir; do
  [ -f "tc/TcExt.$ext" ] || fail "expected the compile to write tc/TcExt.$ext"
done
# the toolchain's files without their `.olean.private` (an incomplete copy), and a directory that no pack holds
for m in TcPure TcExt; do
  for ext in olean olean.server ir.sig ir; do cp "tc/$m.$ext" "partial/$m.$ext"; done
done
cp tc/TcPlain.olean partial/
cp tc/TcPure.* unpacked/
cat > Pack.lean <<'END'
import Lean.PaperLean.OLeanPack
def main (args : List String) : IO UInt32 := do
  let [root, out] := args | return 2
  let n ← Lean.PaperLean.OLeanPack.create #[root] out
  IO.println s!"packed {n} files of {root}"
  return 0
END
for d in tc other partial; do run lean --run Pack.lean "$ROOT/$d" "$ROOT/$d.paperlean"; done
run env LEAN_OLEAN_PACK="$ROOT/tc.paperlean" LEAN_PATH="$ROOT/tc" lean --run "$TEST_DIR/paperlean/native_toolchain_differs.lean" tc "$ROOT"
run env LEAN_OLEAN_PACK="$ROOT/tc.paperlean" LEAN_PATH="$ROOT/other" lean --run "$TEST_DIR/paperlean/native_toolchain_differs.lean" tc "$ROOT"
run env LEAN_OLEAN_PACK="$ROOT/other.paperlean" LEAN_PATH="$ROOT/tc" lean --run "$TEST_DIR/paperlean/native_toolchain_differs.lean" other "$ROOT"
run env LEAN_OLEAN_PACK="$ROOT/partial.paperlean" lean --run "$TEST_DIR/paperlean/native_toolchain_differs.lean" partial "$ROOT"
