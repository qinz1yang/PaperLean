# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Tests that native libraries of packages (`src/paperlean/native_libs.cpp`, `verify`) run nothing that
# Lean's interpreter would not: a module that declares `@[extern]` functions (the interpreter calls
# none of a package's) or has `builtin_initialize` declarations (only native initializers run them)
# is interpreted, with the modules that import it, also if an import has only its IR; native libraries
# serve an import only while no module initializer (outside Lean's own code) has run in the process,
# natively or in the interpreter: when the process imports a module again, none of its initializers
# runs again, whichever phase the later import asks for, its code is interpreted, also with the same
# files, and the values of `[init]` declarations that the first initialization stored are kept by
# name, as Lean keeps them; a module whose native initializers would run its `[init]` declarations
# in another order than Lean's interpreter is interpreted.

cp native_helper.lean "$TMP_DIR/"
OFFICIAL=${OFFICIAL_LEAN_TOOLCHAIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0}
[ -x "$OFFICIAL/bin/lean" ] ||
  fail "official Lean v4.36.0 is not at $OFFICIAL (set OFFICIAL_LEAN_TOOLCHAIN to where it is)"
SRC="$TMP_DIR/src"
LIB="$TMP_DIR/lib"
mkdir -p "$SRC" "$LIB"
cd "$SRC"

cat > "$TMP_DIR/pack.lean" <<'END'
import Lean.PaperLean.OLeanPack
def main (args : List String) : IO Unit := do
  let n ← Lean.PaperLean.OLeanPack.create #[args[1]!] args[0]!
  IO.println s!"packed: {decide (n > 0)}"
END
# Compiles modules to `.olean` and `.c` files, links them into <library>, writes its manifest, and
# packs all of them: build <name> <module>...
build() {
  local name=$1; shift
  local cs=()
  for m in "$@"; do
    run env LEAN_PATH="$LIB" lean -o "$LIB/$m.olean" -i "$LIB/$m.ilean" -c "$TMP_DIR/$m.c" $m.lean
    cs+=("$TMP_DIR/$m.c")
  done
  run leanc -shared -DLEAN_EXPORTING -o "$TMP_DIR/$name.so" "${cs[@]}"
  capture env LEAN_PATH="$LIB" lean --run "$TMP_DIR/native_helper.lean" manifest "$TMP_DIR/$name.paperlean" "$TMP_DIR/$name.so" "$TMP_DIR" "$@"
  check_out_contains "manifest written"
  capture lean --run "$TMP_DIR/pack.lean" "$TMP_DIR/n.paperlean" "$LIB"
  check_out_contains "packed: true"
}
# Whether the output of the last command, without the timing lines, is that in <file>:
# same_output <file> <what>
same_output() {
  { grep -v "^paperlean-" "$CAPTURED.out.produced" || true; } | $DIFF -- "$1" - || fail "the output differs: $2"
}
# Whether the timing output of the last command has exactly one line `paperlean-timing <mark>...`: once <mark> <what>
once() {
  [[ $(grep -c "^paperlean-timing $1" "$CAPTURED.out.produced") == 1 ]] || fail "expected one '$1' mark: $2"
}
# Runs <file> with the native libraries <name>..., expecting exit code <code>:
# native <code> <file> <name>...
native() {
  local code=$1 f=$2; shift 2
  local libs=()
  for n in "$@"; do libs+=("$TMP_DIR/$n.paperlean"); done
  capture_exit "$code" env LEAN_PATH="$LIB" LEAN_OLEAN_PACK="$TMP_DIR/n.paperlean" \
    PAPERLEAN_NATIVE_LIBS="$(IFS=:; echo "${libs[*]}")" PAPERLEAN_IMPORT_TIMING=1 lean "$f"
}

# A package's `@[extern]` function: Lean's interpreter finds no implementation, also when another
# module exports a function under its symbol, and `native_decide` fails.
cat > XB.lean <<'END'
@[extern "lean_paperlean_test_myfn"] opaque myFn : Nat → Nat
END
cat > XA.lean <<'END'
import XB
@[export lean_paperlean_test_myfn] def myImpl (n : Nat) : Nat := n + 1000
END
cat > XN.lean <<'END'
import XB
@[noinline] def useIt (n : Nat) : Nat := myFn n + 1
END
cat > UseX.lean <<'END'
import XA
import XN
theorem t : useIt 1 = 1002 := by native_decide
END
build libx XB XA XN
capture_exit 1 env LEAN_PATH="$LIB" lean UseX.lean
check_out_contains "Could not find native implementation of external declaration 'myFn'"
native 1 UseX.lean libx
check_out_contains "Could not find native implementation of external declaration 'myFn'"
check_out_contains "paperlean-timing native libs=0 modules=0"

# A package's `builtin_initialize`: importing the module runs it only natively, so it is interpreted
# and the attribute it would register is unknown, as in Lean.
cat > BA.lean <<'END'
import Lean
open Lean
builtin_initialize registerBuiltinAttribute {
  name := `myattr, descr := "registered by `builtin_initialize`", add := fun _ _ _ => pure () }
END
cat > BB.lean <<'END'
import BA
def bb : Nat := 2
END
cat > UseBA.lean <<'END'
import BB
@[myattr] def foo : Nat := 1
END
build liba BA BB
capture_exit 1 env LEAN_PATH="$LIB" lean UseBA.lean
check_out_contains "Unknown attribute"
native 1 UseBA.lean liba
check_out_contains "Unknown attribute"

# A second import of a module in the same process, after its initializers ran natively: they do not
# run again (registering the extension twice would fail).
cat > E1.lean <<'END'
import Lean
open Lean
initialize myExt : SimplePersistentEnvExtension Nat (List Nat) ←
  registerSimplePersistentEnvExtension { addEntryFn := fun l n => n :: l, addImportedFn := fun _ => [] }
def ef (n : Nat) : Nat := n + 1
END
cat > UseE.lean <<'END'
import Lean
import E1
open Lean in
#eval show IO Unit from do
  (unsafe enableInitializersExecution : IO Unit)
  let env ← importModules #[{ module := `E1 }] {} (loadExts := true)
  IO.println s!"imported again: {env.contains `ef}"
#eval ef 1
END
build libe E1
capture_exit 0 env LEAN_PATH="$LIB" lean UseE.lean
check_out_contains "imported again: true"
native 0 UseE.lean libe
check_out_contains "paperlean-timing native libs=1 modules=1"
check_out_contains "imported again: true"

# A module whose code Lean loaded otherwise (`--load-dynlib`) while a library has it too: the
# library's code for the module's importers would use the library's copy of the module's state, so
# it is not used, and the state is one, as in Lean.
cat > C1.lean <<'END'
initialize counter : IO.Ref Nat ← IO.mkRef 0
def bump : IO Nat := do counter.modify (· + 1); counter.get
END
cat > C2.lean <<'END'
import C1
@[noinline] def bump2 : IO Nat := bump
END
cat > UseC.lean <<'END'
import C2
#eval bump
#eval bump2
#eval bump
END
build libc C1 C2
run leanc -shared -DLEAN_EXPORTING -o "$TMP_DIR/libpre.so" "$TMP_DIR/C1.c"
capture_exit 0 env LEAN_PATH="$LIB" lean --load-dynlib="$TMP_DIR/libpre.so" UseC.lean
printf '1\n2\n3\n' | $DIFF -- - "$CAPTURED.out.produced" || fail "UseC.lean differs from what Lean prints"
capture_exit 0 env LEAN_PATH="$LIB" LEAN_OLEAN_PACK="$TMP_DIR/n.paperlean" \
  PAPERLEAN_NATIVE_LIBS="$TMP_DIR/libc.paperlean" lean --load-dynlib="$TMP_DIR/libpre.so" UseC.lean
printf '1\n2\n3\n' | $DIFF -- - "$CAPTURED.out.produced" || fail "a module loaded twice has two states"

# The same with C1 compiled into the main program, which Lean's own code is: C2 is interpreted too.
cat > MainC.lean <<'END'
import Lean
import C1
def main (args : List String) : IO UInt32 := do
  Lean.initSearchPath (← Lean.findSysroot)
  unsafe Lean.enableInitializersExecution
  let env? ← Lean.Elab.runFrontend (← IO.FS.readFile args[0]!) {} args[0]! `UseC
  return if env?.isSome then 0 else 1
END
run env LEAN_PATH="$LIB" lean -c "$TMP_DIR/MainC.c" MainC.lean
LEAN_LIBDIR="$(lean --print-libdir)"
if [[ "$(uname)" == Darwin ]]; then
  shared=("$LEAN_LIBDIR"/libInit_shared.dylib "$LEAN_LIBDIR"/libleanshared*.dylib); exports=-Wl,-export_dynamic
else
  shared=("$LEAN_LIBDIR"/libInit_shared.so "$LEAN_LIBDIR"/libleanshared*.so); exports=-rdynamic
fi
run leanc -DLEAN_EXPORTING -o "$TMP_DIR/mainc" "$TMP_DIR/MainC.c" "$TMP_DIR/C1.c" "${shared[@]}" \
  "-Wl,-rpath,$LEAN_LIBDIR" $exports
capture_exit 0 env LEAN_PATH="$LIB" "$TMP_DIR/mainc" UseC.lean
printf '1\n2\n3\n' | $DIFF -- - "$CAPTURED.out.produced" || fail "UseC.lean differs from what Lean prints"
capture_exit 0 env LEAN_PATH="$LIB" LEAN_OLEAN_PACK="$TMP_DIR/n.paperlean" \
  PAPERLEAN_NATIVE_LIBS="$TMP_DIR/libc.paperlean" "$TMP_DIR/mainc" UseC.lean
printf '1\n2\n3\n' | $DIFF -- - "$CAPTURED.out.produced" || fail "a module compiled into the program has two states"

# The same with the `@[extern]` function in a module whose import has only the IR (it is reached
# through a private import of a module imported with `meta import`): the data that the manifest
# recorded tell that the module declares it.
cat > RC.lean <<'END'
module
@[extern "lean_paperlean_test_rcfn"] opaque rcfn : Nat → Nat
@[export lean_paperlean_test_rcfn] def rcimpl (n : Nat) : Nat := n + 1000
public def useRc (n : Nat) : Nat := rcfn n + 1
END
cat > RB.lean <<'END'
module
import RC
public def rbf (n : Nat) : Nat := useRc n
END
cat > UseRB.lean <<'END'
module
meta import RB
theorem t : rbf 1 = 1002 := by native_decide
END
build libr RC RB
capture_exit 1 env LEAN_PATH="$LIB" lean UseRB.lean
check_out_contains "Could not find native implementation of external declaration '_private.RC.0.rcfn'"
native 1 UseRB.lean libr
check_out_contains "Could not find native implementation of external declaration '_private.RC.0.rcfn'"
# ... and with a `builtin_initialize` declaration there.
cat > RD.lean <<'END'
module
public import Lean
open Lean
builtin_initialize registerBuiltinAttribute {
  name := `rdattr, descr := "registered by `builtin_initialize`", add := fun _ _ _ => pure () }
public def rdf (n : Nat) : Nat := n + 1
END
cat > RE.lean <<'END'
module
import RD
public def ref1 (n : Nat) : Nat := rdf n
END
cat > UseRE.lean <<'END'
module
meta import RE
@[rdattr] def foo : Nat := 1
END
build libd RD RE
capture_exit 1 env LEAN_PATH="$LIB" lean UseRE.lean
check_out_contains "Unknown attribute"
native 1 UseRE.lean libd
check_out_contains "Unknown attribute"

# A second import of a module of the same name with other files, after the native initializers of
# the first one ran: its code is interpreted, with the `[init]` values of the first one, as Lean
# keeps them.
cat > S1.lean <<'END'
initialize sRef : IO.Ref Nat ← IO.mkRef 7
@[noinline] def sf (n : Nat) : Nat := n + 1
END
mkdir -p "$TMP_DIR/src2" "$TMP_DIR/lib2"
sed 's/n + 1/n + 2/' S1.lean > "$TMP_DIR/src2/S1.lean"
(cd "$TMP_DIR/src2" && run lean -o "$TMP_DIR/lib2/S1.olean" S1.lean)
cat > UseS.lean <<END
import Lean
import S1
open Lean in
#eval show IO Unit from do
  (unsafe enableInitializersExecution : IO Unit)
  initSearchPath (← findSysroot) [⟨"$TMP_DIR/lib2"⟩]
  let env ← importModules #[{ module := \`S1 }] {} (loadExts := true)
  let f ← IO.ofExcept <| unsafe env.evalConst (Nat → Nat) {} \`sf
  let r ← IO.ofExcept <| unsafe env.evalConst (IO.Ref Nat) {} \`sRef
  r.modify (· + 1)
  IO.println s!"second import: sf 1 = {f 1}, sRef = {← r.get}"
#eval sf 1
#eval show IO Nat from sRef.get
END
build libs S1
capture_exit 0 env LEAN_PATH="$LIB" lean UseS.lean
check_out_contains "second import: sf 1 = 3, sRef = 8"
cp "$CAPTURED.out.produced" "$TMP_DIR/UseS.expected"
native 0 UseS.lean libs
check_out_contains "paperlean-timing native libs=1 modules=1"
same_output "$TMP_DIR/UseS.expected" "a second import of other files of a module"

# A second import in the same process that keeps the packed `.olean` parts of a module whose native initializers
# ran and takes its IR from another build (explicit artifacts): the interpreter runs that IR, as Lean does (the
# ordinary function's new result), and keeps the value of the `[init]` declaration that the native initializer stored.
cat > V1.lean <<'END'
module
public initialize vRef : IO.Ref Nat ← IO.mkRef 7
@[noinline] public def vf (n : Nat) : Nat := n + 1
END
mkdir -p "$TMP_DIR/src3" "$TMP_DIR/lib3"
sed 's/n + 1/n + 2/' V1.lean > "$TMP_DIR/src3/V1.lean"
(cd "$TMP_DIR/src3" && run lean -Dcompiler.postponeCompile=false -o "$TMP_DIR/lib3/V1.olean" -i "$TMP_DIR/lib3/V1.ilean" V1.lean)
cat > UseV.lean <<END
import Lean
import V1
open Lean in
#eval show IO Unit from do
  (unsafe enableInitializersExecution : IO Unit)
  let p (s : String) : System.FilePath := ⟨s⟩
  let arts : NameMap ImportArtifacts := ({} : NameMap ImportArtifacts).insert \`V1 (.ofArrays #[
    #[p "$LIB/V1.olean", p "$LIB/V1.olean.server", p "$LIB/V1.olean.private"],
    #[p "$TMP_DIR/lib3/V1.ir.sig", p "$TMP_DIR/lib3/V1.ir"]])
  let env ← importModules #[{ module := \`V1 }] {} (loadExts := true) (arts := arts)
  let f ← IO.ofExcept <| unsafe env.evalConst (Nat → Nat) {} \`vf
  let r ← IO.ofExcept <| unsafe env.evalConst (IO.Ref Nat) {} \`vRef
  r.modify (· + 1)
  IO.println s!"second import, other IR: vf 1 = {f 1}, vRef = {← r.get}"
#eval vf 1
#eval show IO Nat from vRef.get
END
build libv V1
for ext in olean olean.server olean.private ir.sig ir; do
  [ -f "$LIB/V1.$ext" ] && [ -f "$TMP_DIR/lib3/V1.$ext" ] || fail "expected the compiles to write V1.$ext"
done
cmp -s "$LIB/V1.ir" "$TMP_DIR/lib3/V1.ir" && fail "the two builds' IR of V1 should differ"
capture_exit 0 env LEAN_PATH="$LIB" lean UseV.lean
check_out_contains "second import, other IR: vf 1 = 3, vRef = 8"
cp "$CAPTURED.out.produced" "$TMP_DIR/UseV.expected"
native 0 UseV.lean libv
check_out_contains "paperlean-timing native libs=1 modules=1"
same_output "$TMP_DIR/UseV.expected" "a second import with the packed .olean and other IR"

# A PERSISTENT second import (`leakEnv := true`, which the native libraries' check would serve) of an unchanged wrapper
# `W2` whose dependency `D2` it takes with other IR (explicit artifacts), after both modules' native initializers ran:
# a later import uses no native code (it is not checked: `native later-import`), so the wrapper is interpreted and calls
# the new IR of `df`, as in Lean; the value of `D2`'s `[init]` declaration that the native initializer stored is kept.
cat > D2.lean <<'END'
module
public initialize dRef : IO.Ref Nat ← IO.mkRef 5
@[noinline] public def df (n : Nat) : Nat := n + 1
END
cat > W2.lean <<'END'
module
public import D2
@[noinline] public def wf (n : Nat) : Nat := df n * 10
END
mkdir -p "$TMP_DIR/src4" "$TMP_DIR/lib4"
sed 's/n + 1/n + 2/' D2.lean > "$TMP_DIR/src4/D2.lean"
(cd "$TMP_DIR/src4" && run lean -Dcompiler.postponeCompile=false -o "$TMP_DIR/lib4/D2.olean" -i "$TMP_DIR/lib4/D2.ilean" D2.lean)
cat > UseW.lean <<END
import Lean
import W2
open Lean in
#eval show IO Unit from do
  (unsafe enableInitializersExecution : IO Unit)
  let p (s : String) : System.FilePath := ⟨s⟩
  let arts : NameMap ImportArtifacts := ({} : NameMap ImportArtifacts).insert \`D2 (.ofArrays #[
    #[p "$LIB/D2.olean", p "$LIB/D2.olean.server", p "$LIB/D2.olean.private"],
    #[p "$TMP_DIR/lib4/D2.ir.sig", p "$TMP_DIR/lib4/D2.ir"]])
  let env ← importModules #[{ module := \`W2 }] {} (loadExts := true) (leakEnv := true) (arts := arts)
  let w ← IO.ofExcept <| unsafe env.evalConst (Nat → Nat) {} \`wf
  let r ← IO.ofExcept <| unsafe env.evalConst (IO.Ref Nat) {} \`dRef
  r.modify (· + 1)
  IO.println s!"persistent second import, changed dependency: wf 1 = {w 1}, dRef = {← r.get}"
#eval wf 1
#eval show IO Nat from dRef.get
END
build libw D2 W2
for ext in ir.sig ir; do
  [ -f "$LIB/D2.$ext" ] && [ -f "$TMP_DIR/lib4/D2.$ext" ] || fail "expected the compiles to write D2.$ext"
done
cmp -s "$LIB/D2.ir" "$TMP_DIR/lib4/D2.ir" && fail "the two builds' IR of D2 should differ"
capture_exit 0 env LEAN_PATH="$LIB" lean UseW.lean
check_out_contains "persistent second import, changed dependency: wf 1 = 30, dRef = 6"
cp "$CAPTURED.out.produced" "$TMP_DIR/UseW.expected"
native 0 UseW.lean libw
check_out_contains "paperlean-timing native libs=1 modules=2"
# (only the first import is checked)
once "native libs=" "the persistent second import with a changed dependency"
check_out_contains "paperlean-timing native later-import"
same_output "$TMP_DIR/UseW.expected" "a persistent second import with an unchanged wrapper and a changed dependency"

# A PERSISTENT second import of the SAME files, after the module's native initializers ran: its code is interpreted
# too (before 2026-12-03 the same files kept their native code), its `[init]` value is kept and its initializer does
# not run again; the output equals official Lean 4.36.0's.
cat > L1.lean <<'END'
initialize lRef : IO.Ref Nat ← do IO.println "the initializer of L1 ran"; IO.mkRef 7
@[noinline] def lf (n : Nat) : Nat := n + 1
END
cat > UseL.lean <<'END'
import Lean
import L1
open Lean in
#eval show IO Unit from do
  (unsafe enableInitializersExecution : IO Unit)
  let env ← importModules #[{ module := `L1 }] {} (loadExts := true) (leakEnv := true)
  let f ← IO.ofExcept <| unsafe env.evalConst (Nat → Nat) {} `lf
  let r ← IO.ofExcept <| unsafe env.evalConst (IO.Ref Nat) {} `lRef
  r.modify (· + 1)
  IO.println s!"persistent second import, same files: lf 1 = {f 1}, lRef = {← r.get}"
#eval lf 1
#eval show IO Nat from lRef.get
END
build libl L1
capture_exit 0 env LEAN_PATH="$LIB" "$OFFICIAL/bin/lean" UseL.lean
check_out_contains "persistent second import, same files: lf 1 = 2, lRef = 8"
[[ $(grep -c "the initializer of L1 ran" "$CAPTURED.out.produced") == 1 ]] || fail "official Lean: L1's initializer did not run once"
cp "$CAPTURED.out.produced" "$TMP_DIR/UseL.official"
native 0 UseL.lean libl
check_out_contains "paperlean-timing native libs=1 modules=1"
once "native libs=" "the persistent second import of the same files"
check_out_contains "paperlean-timing native later-import"
same_output "$TMP_DIR/UseL.official" "a persistent second import of the same files"

# The other order: an import that is not persistent (not checked: no native
# code) runs `RI`'s initializer in the interpreter, the value is changed, and a PERSISTENT import follows, of `RI`
# itself or of `RJ`, whose code reads `RI`'s value directly and through `riRead`. Official Lean runs the initializer
# once and reads the changed value everywhere; the later import must not run the native initializer again nor use
# native code that reads a copy of its own (`native later-import`: `interpretedModInits` is not empty).
cat > RI.lean <<'END'
initialize riRef : IO.Ref Nat ← do IO.println "the initializer of RI ran"; IO.mkRef 7
@[noinline] def riRead (_ : Unit) : IO Nat := riRef.get
END
cat > RJ.lean <<'END'
import RI
@[noinline] def rjRead (_ : Unit) : IO Nat := do return (← riRead ()) + (← riRef.get) * 1000
END
# useri <file> <module of the later import> <declaration read>
useri() {
  cat > "$1" <<END
import Lean
open Lean in
#eval show IO Unit from do
  (unsafe enableInitializersExecution : IO Unit)
  let early ← importModules #[{ module := \`RI }] {} (loadExts := true) (leakEnv := false)
  let ref ← IO.ofExcept <| unsafe early.evalConst (IO.Ref Nat) {} \`riRef
  ref.set 42
  (unsafe enableInitializersExecution : IO Unit)
  let later ← importModules #[{ module := \`$2 }] {} (loadExts := true) (leakEnv := true)
  let f ← IO.ofExcept <| unsafe later.evalConst (Unit → IO Nat) {} \`$3
  IO.println s!"interpreted first, persistent $2 later: $3 = {← f ()}"
END
}
useri UseRI.lean RI riRead
useri UseRJ.lean RJ rjRead
build libri RI RJ
for f in UseRI UseRJ; do
  capture_exit 0 env LEAN_PATH="$LIB" "$OFFICIAL/bin/lean" $f.lean
  [[ $(grep -c "the initializer of RI ran" "$CAPTURED.out.produced") == 1 ]] ||
    fail "official Lean, $f: RI's initializer did not run once"
  cp "$CAPTURED.out.produced" "$TMP_DIR/$f.official"
  capture_exit 0 env LEAN_PATH="$LIB" lean $f.lean
  same_output "$TMP_DIR/$f.official" "$f: plain PaperLean and official Lean"
  native 0 $f.lean libri
  once "native libs=" "$f: only the header import is checked"
  check_out_contains "paperlean-timing native later-import"
  same_output "$TMP_DIR/$f.official" "$f: an interpreted import, then a persistent one"
done
grep -q "interpreted first, persistent RI later: riRead = 42" "$TMP_DIR/UseRI.official" || fail "official Lean: riRead"
grep -q "interpreted first, persistent RJ later: rjRead = 42042" "$TMP_DIR/UseRJ.official" || fail "official Lean: rjRead"

# A later import declares the NAME of a natively initialized `[init]` declaration in ANOTHER module:
# official Lean looks a value up by the declaration's name and keeps the
# first one (`ir_interpreter.cpp` `load`, `run_init`: `g_init_globals`), so the later import reads `5` (and `6`, a
# `UInt64`) whether `SecondDef` declares the names as ordinary definitions or `SecondInit` as `initialize`s, whose
# initializer runs, once, and whose value is not kept; the first environment's native code keeps reading its own.
# Not persistent, then persistent. `FirstInit` is native; `FirstScalar`, in the same library, has a scalar value and
# is therefore interpreted (as `PartialScalar` below), as the module count of one shows.
cat > FirstInit.lean <<'END'
initialize retained : Nat ← pure 5
END
cat > FirstScalar.lean <<'END'
initialize retainedU : UInt64 ← pure 6
END
cat > SecondDef.lean <<'END'
def retained : Nat := 9
def retainedU : UInt64 := 10
END
cat > SecondInit.lean <<'END'
initialize retained : Nat ← do IO.println "the initializer of SecondInit ran"; pure 9
initialize retainedU : UInt64 ← pure 10
END
for m in SecondDef SecondInit; do
  run env LEAN_PATH="$LIB" lean -o "$LIB/$m.olean" $m.lean
  cat > Use$m.lean <<END
import Lean
import FirstInit
import FirstScalar
open Lean in
def later (persistent : Bool) : IO Unit := do
  (unsafe enableInitializersExecution : IO Unit)
  let env ← importModules #[{ module := \`$m }] {} (leakEnv := persistent) (loadExts := true)
  let v ← IO.ofExcept <| unsafe env.evalConst Nat {} \`retained
  let u ← IO.ofExcept <| unsafe env.evalConst UInt64 {} \`retainedU
  IO.println s!"later $m (persistent {persistent}): retained = {v}, retainedU = {u}"
#eval later false
#eval later true
#eval retained
#eval retainedU
END
done
build libfirst FirstInit FirstScalar
for m in SecondDef SecondInit; do
  capture_exit 0 env LEAN_PATH="$LIB" "$OFFICIAL/bin/lean" Use$m.lean
  check_out_contains "later $m (persistent false): retained = 5, retainedU = 6"
  check_out_contains "later $m (persistent true): retained = 5, retainedU = 6"
  cp "$CAPTURED.out.produced" "$TMP_DIR/Use$m.official"
  capture_exit 0 env LEAN_PATH="$LIB" lean Use$m.lean
  same_output "$TMP_DIR/Use$m.official" "Use$m: plain PaperLean and official Lean"
  native 0 Use$m.lean libfirst
  check_out_contains "paperlean-timing native libs=1 modules=1"
  same_output "$TMP_DIR/Use$m.official" "Use$m: a later import's declaration of a natively initialized name"
done
[[ $(grep -c "the initializer of SecondInit ran" "$TMP_DIR/UseSecondInit.official") == 1 ]] ||
  fail "official Lean: SecondInit's initializer did not run once"

# An initializer that FAILS after others stored values: Lean stores each value
# once its initializer succeeded (`run_init`), so after the error (caught) a later import that declares the same names
# reads the values stored BEFORE the failure (`0`, `5`, the reference, which `AfterObj`'s own initializer of the name
# does not replace) and its own for those AFTER it. `PartialObj`'s
# values are objects: its native initializer stores them, and exactly those before the failure are kept, the error
# itself propagated. `PartialScalar` has `UInt64` values, a valid `0` before the failure: a native global would not
# show whether it was stored, so that module is interpreted (its stored `0` is kept). Not persistent, then persistent.
cat > PartialObj.lean <<'END'
initialize partZero : Nat ← pure 0
initialize partBefore : Nat ← pure 5
initialize partRef : IO.Ref Nat ← IO.mkRef 6
initialize do
  if (← IO.getEnv "NATIVE_EXACT_PARTIAL_INIT") == some "1" then
    throw <| IO.userError "the initializer of PartialObj failed"
initialize partAfter : Nat ← pure 7
END
cat > AfterObj.lean <<'END'
def partZero : Nat := 8
def partBefore : Nat := 9
def partAfter : Nat := 19
initialize partRef : IO.Ref Nat ← IO.mkRef 60
END
cat > PartialScalar.lean <<'END'
initialize scalBefore : UInt64 ← pure 0
initialize do
  if (← IO.getEnv "NATIVE_EXACT_PARTIAL_INIT") == some "1" then
    throw <| IO.userError "the initializer of PartialScalar failed"
initialize scalAfter : UInt64 ← pure 7
END
cat > AfterScalar.lean <<'END'
def scalBefore : UInt64 := 9
def scalAfter : UInt64 := 19
END
for m in AfterObj AfterScalar; do run env LEAN_PATH="$LIB" lean -o "$LIB/$m.olean" $m.lean; done
# usepartial <file> <failing module> <later module> <type> <names...>
usepartial() {
  local f=$1 first=$2 later=$3 ty=$4; shift 4
  local names=""
  for n in "$@"; do names="$names, \`$n"; done
  cat > "$f" <<END
import Lean
open Lean in
#eval show IO Unit from do
  (unsafe enableInitializersExecution : IO Unit)
  try
    let _ ← importModules #[{ module := \`$first }] {} (leakEnv := true) (loadExts := true)
    IO.println "unexpected successful import"
  catch err => IO.println s!"caught: {err}"
  for leak in [false, true] do
    (unsafe enableInitializersExecution : IO Unit)
    let env ← importModules #[{ module := \`$later }] {} (leakEnv := leak) (loadExts := true)
    for n in [${names#, }] do
      match unsafe env.evalConst $ty {} n with
      | .ok v => IO.println s!"after the failure (persistent {leak}): {n} = {v}"
      | .error e => IO.println s!"after the failure (persistent {leak}): {n}: {e}"
    if let .ok r := unsafe env.evalConst (IO.Ref Nat) {} \`partRef then
      IO.println s!"after the failure (persistent {leak}): partRef = {← r.get}"
END
}
usepartial UsePartialObj.lean PartialObj AfterObj Nat partZero partBefore partAfter
usepartial UsePartialScalar.lean PartialScalar AfterScalar UInt64 scalBefore scalAfter
build libpartial PartialObj PartialScalar
for f in UsePartialObj UsePartialScalar; do
  capture_exit 0 env NATIVE_EXACT_PARTIAL_INIT=1 LEAN_PATH="$LIB" "$OFFICIAL/bin/lean" $f.lean
  check_out_contains "failed"
  cp "$CAPTURED.out.produced" "$TMP_DIR/$f.official"
  capture_exit 0 env NATIVE_EXACT_PARTIAL_INIT=1 LEAN_PATH="$LIB" lean $f.lean
  same_output "$TMP_DIR/$f.official" "$f: plain PaperLean and official Lean"
  capture_exit 0 env NATIVE_EXACT_PARTIAL_INIT=1 LEAN_PATH="$LIB" LEAN_OLEAN_PACK="$TMP_DIR/n.paperlean" \
    PAPERLEAN_NATIVE_LIBS="$TMP_DIR/libpartial.paperlean" PAPERLEAN_IMPORT_TIMING=1 lean $f.lean
  cp "$CAPTURED.out.produced" "$TMP_DIR/$f.native"
  same_output "$TMP_DIR/$f.official" "$f: an initializer that fails after others stored values"
done
for leak in false true; do
  for v in "partZero = 0" "partBefore = 5" "partAfter = 19" "partRef = 6"; do
    grep -qF "after the failure (persistent $leak): $v" "$TMP_DIR/UsePartialObj.official" ||
      fail "official Lean, PartialObj: expected $v (persistent $leak)"
  done
  for v in "scalBefore = 0" "scalAfter = 19"; do
    grep -qF "after the failure (persistent $leak): $v" "$TMP_DIR/UsePartialScalar.official" ||
      fail "official Lean, PartialScalar: expected $v (persistent $leak)"
  done
done
grep -q "caught: the initializer of PartialObj failed" "$TMP_DIR/UsePartialObj.official" || fail "official Lean: PartialObj's error"
# (the native path: PartialObj's code and initializer are native, PartialScalar's are not)
grep -q "^paperlean-timing native libs=1 modules=1 " "$TMP_DIR/UsePartialObj.native" || fail "PartialObj is not native"
grep -q "^paperlean-timing native libs=0 modules=0 meta=0 verified=1 " "$TMP_DIR/UsePartialScalar.native" ||
  fail "PartialScalar should be interpreted"

# A nested import that an initializer starts: Lean makes each value visible by
# name as soon as its initializer succeeded (`run_init`), so a nested import that a later initializer starts reads
# `nestedStored = 5` (stored by `NestedEarly`), not its own module's `9`. And a value that a nested import's initializer
# stores FIRST under a name that a later module declares (`nestedLater`: 60) is the one Lean keeps: that module's own
# initializer of the name runs, and its code (`outerReadsLater`, called by the file) reads 60. `NestedEarly` and
# `NestedLate` are native: each value they store is made visible when it is stored (`begin_native_initializer`), and a
# global takes the value kept first. `NestedImporter`, whose initializer imports, is interpreted (`importReachers`:
# Lean runs that initializer as one interpreter run, which native code would not reproduce). (Code that reads
# `nestedLater` in a constant, an initializer or a closed term would make its module impure: `outerReadsLater` takes an
# argument.)
cat > NestedInner.lean <<'END'
def nestedStored : Nat := 9
END
cat > NestedInit.lean <<'END'
initialize nestedLater : Nat ← do IO.println "the initializer of NestedInit ran"; pure 60
END
cat > NestedEarly.lean <<'END'
initialize nestedStored : Nat ← pure 5
END
cat > NestedImporter.lean <<'END'
import Lean
open Lean
initialize do
  if (← IO.getEnv "NATIVE_EXACT_NESTED") == some "1" then
    (unsafe enableInitializersExecution : IO Unit)
    let inner ← importModules #[{ module := `NestedInner }] {} (leakEnv := false) (loadExts := true)
    IO.println s!"nested observed {← IO.ofExcept <| unsafe inner.evalConst Nat {} `nestedStored}"
    (unsafe enableInitializersExecution : IO Unit)
    let init ← importModules #[{ module := `NestedInit }] {} (leakEnv := false) (loadExts := true)
    IO.println s!"nested NestedInit: nestedLater = {← IO.ofExcept <| unsafe init.evalConst Nat {} `nestedLater}"
END
cat > NestedLate.lean <<'END'
initialize nestedLater : Nat ← do IO.println "the initializer of NestedLate's nestedLater ran"; pure 6
@[noinline] def outerReadsLater (n : Nat) : Nat := nestedLater + n
END
cat > UseNested.lean <<'END'
import NestedEarly
import NestedImporter
import NestedLate
#eval nestedStored
#eval nestedLater
#eval s!"outer reads nestedLater = {outerReadsLater 0}"
END
for m in NestedInner NestedInit; do run env LEAN_PATH="$LIB" lean -o "$LIB/$m.olean" $m.lean; done
build libnested NestedEarly NestedImporter NestedLate
capture_exit 0 env NATIVE_EXACT_NESTED=1 LEAN_PATH="$LIB" "$OFFICIAL/bin/lean" UseNested.lean
check_out_contains "nested observed 5"
check_out_contains "nested NestedInit: nestedLater = 60"
check_out_contains "outer reads nestedLater = 60"
[[ $(grep -c "the initializer of NestedLate's nestedLater ran" "$CAPTURED.out.produced") == 1 ]] ||
  fail "official Lean: NestedLate's initializer of nestedLater did not run once"
cp "$CAPTURED.out.produced" "$TMP_DIR/UseNested.official"
capture_exit 0 env NATIVE_EXACT_NESTED=1 LEAN_PATH="$LIB" lean UseNested.lean
same_output "$TMP_DIR/UseNested.official" "UseNested: plain PaperLean and official Lean"
capture_exit 0 env NATIVE_EXACT_NESTED=1 LEAN_PATH="$LIB" LEAN_OLEAN_PACK="$TMP_DIR/n.paperlean" \
  PAPERLEAN_NATIVE_LIBS="$TMP_DIR/libnested.paperlean" PAPERLEAN_IMPORT_TIMING=1 lean UseNested.lean
# (NestedEarly and NestedLate native, NestedImporter not)
check_out_contains "paperlean-timing native libs=1 modules=2 meta=0 verified=3"
same_output "$TMP_DIR/UseNested.official" "UseNested: nested imports beside native initializers"

# Ordinary constants under a name that another environment's initializer gives a value: Lean's interpreter looks
# every constant up by name in its table of initialized values first
# (`ir_interpreter.cpp` `load`), so once `CInner`'s initializer kept `cOrdinary := 60`, code that reads the constant
# `cOrdinary` of `COuter` (`cRead`) gives `61`, after a nested import that `CImporter`'s initializer runs during the
# import and after a later import alike. `COuter` is native; the code that reads `cOrdinary` is interpreted from then
# on (`note_init_value_kept`); `CImporter`, whose initializer imports, is interpreted (`importReachers`).
for c in nested later; do
  D="$TMP_DIR/shadow-$c"; mkdir -p "$D/lib"
  ( cd "$D"
  printf 'initialize cOrdinary : Nat ← pure 60\n' > CInner.lean
  cat > COuter.lean <<'END'
@[noinline] opaque cOrdinary : Nat := 6
@[noinline] def cRead (n : Nat) : Nat := cOrdinary + n
END
  if [ $c = nested ]; then
    cat > CImporter.lean <<'END'
import Lean
open Lean
initialize do
  if (← IO.getEnv "NATIVE_EXACT_SHADOW") == some "1" then
    (unsafe enableInitializersExecution : IO Unit)
    let inner ← importModules #[{ module := `CInner }] {} (leakEnv := false) (loadExts := true)
    IO.println s!"inner value {← IO.ofExcept <| unsafe inner.evalConst Nat {} `cOrdinary}"
END
    printf 'import COuter\nimport CImporter\n#eval cOrdinary\n#eval cRead 1\n' > UseC.lean
  else
    cat > UseC.lean <<'END'
import Lean
import COuter
#eval cRead 2
open Lean in
#eval show IO Unit from do
  (unsafe enableInitializersExecution : IO Unit)
  let inner ← importModules #[{ module := `CInner }] {} (leakEnv := true) (loadExts := true)
  IO.println s!"inner value {← IO.ofExcept <| unsafe inner.evalConst Nat {} `cOrdinary}"
#eval cOrdinary
#eval cRead 1
END
  fi
  run env LEAN_PATH="$D/lib" lean -o "$D/lib/CInner.olean" CInner.lean
  run env LEAN_PATH="$D/lib" lean -o "$D/lib/COuter.olean" -i "$D/lib/COuter.ilean" -c "$D/COuter.c" COuter.lean
  if [ $c = nested ]; then run env LEAN_PATH="$D/lib" lean -o "$D/lib/CImporter.olean" CImporter.lean; fi
  run leanc -shared -DLEAN_EXPORTING -o "$D/libc.so" "$D/COuter.c"
  capture env LEAN_PATH="$D/lib" lean --run "$TMP_DIR/native_helper.lean" manifest "$D/libc.paperlean" "$D/libc.so" "$D" COuter
  check_out_contains "manifest written"
  capture lean --run "$TMP_DIR/pack.lean" "$D/n.paperlean" "$D/lib"
  check_out_contains "packed: true"
  capture_exit 0 env NATIVE_EXACT_SHADOW=1 LEAN_PATH="$D/lib" "$OFFICIAL/bin/lean" UseC.lean
  check_out_contains "61"
  cp "$CAPTURED.out.produced" "$D/official"
  capture_exit 0 env NATIVE_EXACT_SHADOW=1 LEAN_PATH="$D/lib" lean UseC.lean
  same_output "$D/official" "shadow-$c: plain PaperLean and official Lean"
  capture_exit 0 env NATIVE_EXACT_SHADOW=1 LEAN_PATH="$D/lib" LEAN_OLEAN_PACK="$D/n.paperlean" \
    PAPERLEAN_NATIVE_LIBS="$D/libc.paperlean" PAPERLEAN_IMPORT_TIMING=1 lean UseC.lean
  check_out_contains "paperlean-timing native libs=1 modules=1"
  same_output "$D/official" "shadow-$c: an ordinary constant whose name another environment's initializer gives a value" )
done
# A constant computed from the name (`cDerived := cBase + 1`): native code computed
# it once, at import; Lean's interpreter evaluates it again after the later import, from the value kept by name, so
# `dRead 0` gives `61` there (and `7` before). The code that can read `cBase` (`cBase`, `cDerived`, `dRead`,
# `dCallback`) is interpreted from then on (`note_init_value_kept`); the first `dRead 0` runs natively (the native path
# is active). A partial application of `dCallback` saved before the import is a
# stub closure, as Lean's interpreter makes it: called afterwards it gives `62`, as Lean gives.
D="$TMP_DIR/shadow-derived"; mkdir -p "$D/lib"
( cd "$D"
printf 'initialize cBase : Nat ← pure 60\n' > DInner.lean
cat > DOuter.lean <<'END'
@[noinline] opaque cBase : Nat := 6
def cDerived : Nat := cBase + 1
@[noinline] def dRead (n : Nat) : Nat := cDerived + n
@[noinline] def dOther (n : Nat) : Nat := n + 100
@[noinline] def dCallback (seed offset : Nat) : Nat := cDerived + (seed + offset)
END
cat > UseD.lean <<'END'
import Lean
import DOuter
#eval dRead 0
open Lean in
#eval show IO Unit from do
  (unsafe enableInitializersExecution : IO Unit)
  let seed := (← IO.getEnv "NATIVE_EXACT_NO_SUCH_VARIABLE").getD ""
  let saved ← IO.mkRef (dCallback seed.length)
  try
    let _ ← importModules #[{ module := `DInner }] {} (leakEnv := true) (loadExts := true)
    IO.println "imported"
    IO.println s!"saved callback {(← saved.get) 1}"
  catch e => IO.println s!"import failed: {e}"
#eval dRead 0
#eval cDerived
#eval dOther 1
END
run env LEAN_PATH="$D/lib" lean -o "$D/lib/DInner.olean" DInner.lean
run env LEAN_PATH="$D/lib" lean -o "$D/lib/DOuter.olean" -i "$D/lib/DOuter.ilean" -c "$D/DOuter.c" DOuter.lean
run leanc -shared -DLEAN_EXPORTING -o "$D/libd.so" "$D/DOuter.c"
capture env LEAN_PATH="$D/lib" lean --run "$TMP_DIR/native_helper.lean" manifest "$D/libd.paperlean" "$D/libd.so" "$D" DOuter
check_out_contains "manifest written"
capture lean --run "$TMP_DIR/pack.lean" "$D/n.paperlean" "$D/lib"
capture_exit 0 env LEAN_PATH="$D/lib" "$OFFICIAL/bin/lean" UseD.lean
check_out_contains "imported"
check_out_contains "61"
check_out_contains "saved callback 62"
cp "$CAPTURED.out.produced" "$D/official"
capture_exit 0 env LEAN_PATH="$D/lib" lean UseD.lean
same_output "$D/official" "shadow-derived: plain PaperLean and official Lean"
capture_exit 0 env LEAN_PATH="$D/lib" LEAN_OLEAN_PACK="$D/n.paperlean" PAPERLEAN_NATIVE_LIBS="$D/libd.paperlean" \
  PAPERLEAN_IMPORT_TIMING=1 lean UseD.lean
check_out_contains "paperlean-timing native libs=1 modules=1"
same_output "$D/official" "shadow-derived: a constant computed from the name" )
# The same during the native import (`shadow-pending`): `PM`'s initializer imports `PInner`, whose initializer keeps
# `pBase := 60`, a constant of `PB`, and then reads it through `pBaseRead` (Lean prints
# `resumed value 61`, as one interpreter run reads it after the import); `PP`, later in the same import, has
# `initialize pVal ← ... pure (pBaseRead 1)`: Lean runs it afterwards and reads 60 (`pVal = 61`). `PM`, whose
# initializer imports, is interpreted (`importReachers`); `PP`'s native initializer had not started, so `PP` (with its
# importers) is interpreted instead, its initializer running once; `PB` stays native.
D="$TMP_DIR/shadow-pending"; mkdir -p "$D/lib"
( cd "$D"
printf 'initialize pBase : Nat ← pure 60\n' > PInner.lean
printf '@[noinline] opaque pBase : Nat := 6\n@[noinline] def pBaseRead (n : Nat) : Nat := pBase + n\n' > PB.lean
cat > PM.lean <<'END'
import Lean
import PB
open Lean
initialize do
  if (← IO.getEnv "NATIVE_EXACT_SHADOW") == some "1" then
    (unsafe enableInitializersExecution : IO Unit)
    let inner ← importModules #[{ module := `PInner }] {} (leakEnv := false) (loadExts := true)
    IO.println s!"inner value {← IO.ofExcept <| unsafe inner.evalConst Nat {} `pBase}"
    let offset := (← IO.getEnv "NATIVE_EXACT_SHADOW").getD ""
    IO.println s!"resumed value {pBaseRead offset.length}"
END
cat > PP.lean <<'END'
import PB
initialize pVal : Nat ← do IO.println "the initializer of pVal ran"; pure (pBaseRead 1)
@[noinline] def pRead (n : Nat) : Nat := pVal + n
END
printf 'import PB\nimport PM\nimport PP\n#eval pVal\n#eval pRead 0\n#eval pBaseRead 1\n' > UseP.lean
run env LEAN_PATH="$D/lib" lean -o "$D/lib/PInner.olean" PInner.lean
for m in PB PM PP; do
  run env LEAN_PATH="$D/lib" lean -o "$D/lib/$m.olean" -i "$D/lib/$m.ilean" -c "$D/$m.c" $m.lean
done
run leanc -shared -DLEAN_EXPORTING -o "$D/libp.so" "$D/PB.c" "$D/PM.c" "$D/PP.c"
capture env LEAN_PATH="$D/lib" lean --run "$TMP_DIR/native_helper.lean" manifest "$D/libp.paperlean" "$D/libp.so" "$D" PB PM PP
check_out_contains "manifest written"
capture lean --run "$TMP_DIR/pack.lean" "$D/n.paperlean" "$D/lib"
capture_exit 0 env NATIVE_EXACT_SHADOW=1 LEAN_PATH="$D/lib" "$OFFICIAL/bin/lean" UseP.lean
check_out_contains "resumed value 61"
check_out_contains "61"
[[ $(grep -c "the initializer of pVal ran" "$CAPTURED.out.produced") == 1 ]] || fail "official Lean: pVal's initializer did not run once"
cp "$CAPTURED.out.produced" "$D/official"
capture_exit 0 env NATIVE_EXACT_SHADOW=1 LEAN_PATH="$D/lib" lean UseP.lean
same_output "$D/official" "shadow-pending: plain PaperLean and official Lean"
capture_exit 0 env NATIVE_EXACT_SHADOW=1 LEAN_PATH="$D/lib" LEAN_OLEAN_PACK="$D/n.paperlean" \
  PAPERLEAN_NATIVE_LIBS="$D/libp.paperlean" PAPERLEAN_IMPORT_TIMING=1 lean UseP.lean
# (PB and PP verified usable when the import starts, PM not: its initializer imports)
check_out_contains "paperlean-timing native libs=1 modules=2 meta=0 verified=3"
same_output "$D/official" "shadow-pending: an initializer and a later module's initializer read a name kept during the import" )

# Initialized values are kept by NAME, as official Lean keeps them (`g_init_globals`, and a module's initializers run
# once, `interpretedModInits`): a later import of `X1` (other files) where `xa` became an ordinary definition (same
# name and type) still gets the value that the first import's initializer stored, and one where `xb` became an
# `initialize` gets none (the error of official Lean). Checked for a non-persistent and a persistent second import;
# the output must equal official Lean 4.36.0's, and plain PaperLean's.
cat > X1.lean <<'END'
initialize xa : Nat ← pure 5
def xb : Nat := 9
@[noinline] def xf (n : Nat) : Nat := n + 1
END
mkdir -p "$TMP_DIR/src5" "$TMP_DIR/lib5"
cat > "$TMP_DIR/src5/X1.lean" <<'END'
def xa : Nat := 9
initialize xb : Nat ← pure 5
@[noinline] def xf (n : Nat) : Nat := n + 2
END
(cd "$TMP_DIR/src5" && run lean -o "$TMP_DIR/lib5/X1.olean" X1.lean)
cat > UseX.lean <<END
import Lean
import X1
open Lean in
def second (leak : Bool) : IO Unit := do
  (unsafe enableInitializersExecution : IO Unit)
  initSearchPath (← findSysroot) [⟨"$TMP_DIR/lib5"⟩]
  let env ← importModules #[{ module := \`X1 }] {} (loadExts := true) (leakEnv := leak)
  for n in [\`xa, \`xb] do
    match unsafe env.evalConst Nat {} n with
    | .ok v => IO.println s!"second import (persistent {leak}): {n} = {v}"
    | .error e => IO.println s!"second import (persistent {leak}): {n}: {e}"
  match unsafe env.evalConst (Nat → Nat) {} \`xf with
  | .ok f => IO.println s!"second import (persistent {leak}): xf 1 = {f 1}"
  | .error e => IO.println s!"second import (persistent {leak}): xf: {e}"
#eval second false
#eval second true
#eval xa
#eval xb
END
build libx2 X1
capture_exit 0 env LEAN_PATH="$LIB" "$OFFICIAL/bin/lean" UseX.lean
check_out_contains "second import (persistent false): xa = 5"
check_out_contains "second import (persistent false): xb: cannot evaluate \`[init]\` declaration 'xb' in the same module"
cp "$CAPTURED.out.produced" "$TMP_DIR/UseX.official"
capture_exit 0 env LEAN_PATH="$LIB" lean UseX.lean
same_output "$TMP_DIR/UseX.official" "plain PaperLean and official Lean, initializers across imports"
native 0 UseX.lean libx2
check_out_contains "paperlean-timing native libs=1 modules=1"
once "native libs=" "initializers across imports"
check_out_contains "paperlean-timing native later-import"
same_output "$TMP_DIR/UseX.official" "native code and official Lean, initializers across imports"

# A later import of a module whose native initializers ran asks for those of another phase (that of
# a `module` after an import that is not one, and the other way round): they do not run again.
cat > T1.lean <<'END'
module
initialize IO.println "the initializer of T1 ran"
public def tf (n : Nat) : Nat := n + 1
END
cat > UseT.lean <<'END'
import Lean
import T1
open Lean in
#eval show IO Unit from do
  (unsafe enableInitializersExecution : IO Unit)
  let env ← importModules #[{ module := `T1 }] {} (loadExts := true) (level := .exported)
  IO.println s!"imported as a module: {env.contains `tf}"
END
cat > UseT2.lean <<'END'
module
meta import Lean
import Lean.ImportingFlag
meta import T1
open Lean in
#eval show IO Unit from do
  (unsafe enableInitializersExecution : IO Unit)
  let env ← importModules #[{ module := `T1 }] {} (loadExts := true)
  IO.println s!"imported, not as a module: {env.contains `tf}"
END
build libt T1
for f in UseT UseT2; do
  capture_exit 0 env LEAN_PATH="$LIB" lean $f.lean
  cp "$CAPTURED.out.produced" "$TMP_DIR/$f.expected"
  [[ $(grep -c "the initializer of T1 ran" "$TMP_DIR/$f.expected") == 1 ]] || fail "$f: T1's initializer did not run once in Lean"
  native 0 $f.lean libt
  check_out_contains "paperlean-timing native libs=1 modules=1"
  same_output "$TMP_DIR/$f.expected" "$f: a later import asking for another phase's initializer"
done

# A module with `[init]` declarations of both phases: its native initializers would run them in
# another order than Lean's interpreter, so it is interpreted.
cat > U1.lean <<'END'
module
meta initialize IO.println "compile-time initialization of U1"
initialize IO.println "run-time initialization of U1"
public def uf (n : Nat) : Nat := n + 1
END
cat > UseU.lean <<'END'
import U1
#eval uf 1
END
cat > UseU2.lean <<'END'
module
meta import U1
#eval uf 1
END
build libu U1
for f in UseU UseU2; do
  capture_exit 0 env LEAN_PATH="$LIB" lean $f.lean
  cp "$CAPTURED.out.produced" "$TMP_DIR/$f.expected"
  native 0 $f.lean libu
  same_output "$TMP_DIR/$f.expected" "$f: initializers of both phases"
done

# Modules of a package (`--setup`), whose symbols have its prefix: a module whose native code is not
# used is interpreted without looking up its symbols, unless Lean loaded a shared library, which may
# have them (here `--load-dynlib` of another module of the package with a declaration of the same
# name, whose code Lean then calls, as it calls any code that it finds first).
cat > PNew.lean <<'END'
@[extern "lean_paperlean_test_pnew"] opaque pNewExt : Nat → Nat
def Shared.helper (n : Nat) : Nat := n + 1
def pNewOther (n : Nat) : Nat := Shared.helper n * 2
END
cat > POld.lean <<'END'
def Shared.helper (n : Nat) : Nat := n + 1000
END
cat > PUse.lean <<'END'
import PNew
#eval Shared.helper 5
#eval pNewOther 5
END
cat > PUse2.lean <<'END'
import PNew
#eval Shared.helper 5
END
for m in PNew POld; do
  printf '{"name":"%s","package":"pkg","isModule":false,"dynlibs":[],"importArts":{},"options":{},"plugins":[]}' $m > "$TMP_DIR/$m.setup.json"
  run env LEAN_PATH="$LIB" lean --setup "$TMP_DIR/$m.setup.json" -o "$LIB/$m.olean" -i "$LIB/$m.ilean" -c "$TMP_DIR/$m.c" $m.lean
done
grep -q "lp_pkg_Shared_helper" "$TMP_DIR/PNew.c" || fail "PNew's symbols do not have the package's prefix"
printf '#include <lean/lean.h>\nLEAN_EXPORT lean_object* lean_paperlean_test_pnew(lean_object* x) { return x; }\n' > "$TMP_DIR/pnewext.c"
run leanc -shared -DLEAN_EXPORTING -o "$TMP_DIR/libpnew.so" "$TMP_DIR/PNew.c" "$TMP_DIR/pnewext.c"
run leanc -shared -DLEAN_EXPORTING -o "$TMP_DIR/libpold.so" "$TMP_DIR/POld.c"
capture env LEAN_PATH="$LIB" lean --run "$TMP_DIR/native_helper.lean" manifest "$TMP_DIR/libpnew.paperlean" "$TMP_DIR/libpnew.so" "$TMP_DIR" PNew
check_out_contains "manifest written"
capture lean --run "$TMP_DIR/pack.lean" "$TMP_DIR/n.paperlean" "$LIB"
capture_exit 0 env LEAN_PATH="$LIB" lean PUse.lean
printf '6\n12\n' | $DIFF -- - "$CAPTURED.out.produced" || fail "PUse.lean differs from what Lean prints"
native 0 PUse.lean libpnew
check_out_contains "paperlean-timing native libs=0 modules=0 meta=0 verified=1"
{ grep -v "^paperlean-" "$CAPTURED.out.produced" || true; } | $DIFF -- <(printf '6\n12\n') - ||
  fail "a package's module whose native code is not used"
capture_exit 0 env LEAN_PATH="$LIB" lean --load-dynlib="$TMP_DIR/libpold.so" PUse2.lean
cp "$CAPTURED.out.produced" "$TMP_DIR/PUse2.expected"
capture_exit 0 env LEAN_PATH="$LIB" LEAN_OLEAN_PACK="$TMP_DIR/n.paperlean" PAPERLEAN_NATIVE_LIBS="$TMP_DIR/libpnew.paperlean" \
  lean --load-dynlib="$TMP_DIR/libpold.so" PUse2.lean
$DIFF -- "$TMP_DIR/PUse2.expected" "$CAPTURED.out.produced" || fail "with a library loaded by --load-dynlib"
