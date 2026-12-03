# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Native code is used only for a module whose data and IR the import has from the same unchanged packed module
# (`src/paperlean/native_libs.cpp`, `bound_module_files`; `Lean.PaperLean.noteImportIR`): explicit artifacts
# (`lean --setup`, `importArts`) may take a module's IR from other files than its `.olean` parts, and then the
# interpreter runs that IR, as Lean does, and the library's code of the module is not used. Through the normal
# importer: `MA` (a `module`, `ma n = n + 1`) is in a native library and packed; a same-name `MA` of another build
# has `ma n = n + 2`. The control takes all of `MA`'s artifacts from the packed build (native code used, `2`); the
# mixed selection takes its `.olean` parts from there and its `.ir.sig` and `.ir` from the other build (interpreted:
# `3`, as official Lean gives).
cp native_helper.lean "$TMP_DIR/"
SRC="$TMP_DIR/src"
LIB="$TMP_DIR/lib"
OSRC="$TMP_DIR/othersrc"
OTHER="$TMP_DIR/other"
mkdir -p "$SRC" "$LIB" "$OSRC" "$OTHER"
cd "$SRC"
cat > MA.lean <<'END'
module
public def ma (n : Nat) : Nat := n + 1
END
cat > "$OSRC/MA.lean" <<'END'
module
public def ma (n : Nat) : Nat := n + 2
END
run env LEAN_PATH="$LIB" lean -Dcompiler.postponeCompile=false -o "$LIB/MA.olean" -i "$LIB/MA.ilean" -c "$TMP_DIR/MA.c" MA.lean
(cd "$OSRC" && run lean -Dcompiler.postponeCompile=false -o "$OTHER/MA.olean" -i "$OTHER/MA.ilean" MA.lean)
for ext in olean olean.server olean.private ir.sig ir; do
  [ -f "$LIB/MA.$ext" ] && [ -f "$OTHER/MA.$ext" ] || fail "expected the compiles to write MA.$ext"
done
cmp -s "$LIB/MA.ir" "$OTHER/MA.ir" && fail "the two builds' IR should differ"
run leanc -shared -DLEAN_EXPORTING -o "$TMP_DIR/libm.so" "$TMP_DIR/MA.c"
capture env LEAN_PATH="$LIB" lean --run "$TMP_DIR/native_helper.lean" manifest "$TMP_DIR/libm.paperlean" "$TMP_DIR/libm.so" "$TMP_DIR" MA
check_out_contains "manifest written"
cat > "$TMP_DIR/pack.lean" <<'END'
import Lean.PaperLean.OLeanPack
def main (args : List String) : IO Unit := do
  let n ← Lean.PaperLean.OLeanPack.create #[args[1]!] args[0]!
  IO.println s!"packed: {decide (n > 0)}"
END
capture lean --run "$TMP_DIR/pack.lean" "$TMP_DIR/n.paperlean" "$LIB"
check_out_contains "packed: true"

printf 'import MA\n#eval ma 1\n' > UseM.lean
# setup <file> <directory of the .ir.sig and .ir>
setup() {
  printf '{"name":"UseM","package":"pkg","isModule":false,"dynlibs":[],"importArts":{"MA":[["%s/MA.olean","%s/MA.olean.server","%s/MA.olean.private"],["%s/MA.ir.sig","%s/MA.ir"]]},"options":{},"plugins":[]}' \
    "$LIB" "$LIB" "$LIB" "$2" "$2" > "$1"
}
setup "$TMP_DIR/control.json" "$LIB"
setup "$TMP_DIR/mixed.json" "$OTHER"
# use <setup file>: the import with the native library and the pack
use() {
  capture env LEAN_PATH="$LIB" LEAN_OLEAN_PACK="$TMP_DIR/n.paperlean" PAPERLEAN_NATIVE_LIBS="$TMP_DIR/libm.paperlean" \
    PAPERLEAN_IMPORT_TIMING=1 lean --setup "$1" UseM.lean
}
# result <value>: the output without the timing lines is <value>
result() {
  [ "$({ grep -v '^paperlean-' "$CAPTURED.out.produced" || true; })" = "$1" ] ||
    fail "expected $1: $(cat "$CAPTURED.out.produced")"
}
use "$TMP_DIR/control.json"
check_out_contains "paperlean-timing native libs=1"
result 2
use "$TMP_DIR/mixed.json"
check_out_contains "paperlean-timing native libs=0 modules=0 meta=0"
result 3
# (official Lean's answer for the mixed selection, without PaperLean's data)
capture env LEAN_PATH="$LIB" lean --setup "$TMP_DIR/mixed.json" UseM.lean
result 3
