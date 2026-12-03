/-
The verdict of `native_libs.cpp` (`toolchain_module_differs`, here `Lean.PaperLean.toolchainModuleVerdict`) on a module
of a toolchain library, which no manifest describes: whether its native code can do what interpreting it would not
(`@[extern]` functions, `builtin_initialize` declarations), decided from all of the module's `.olean` parts (a `module`'s
`.olean.private` holds its private declarations' attribute entries), whatever part an import holds (only the IR of a
`module`'s private import: `Lake.Util.String` once made every importer of `Lake.Util.Version` lose its native code).
The evidence must be bound to the files that the import has: a pack's unchanged copy of the module's files, taken from
the toolchain libraries' directory, with every part; a module without such evidence is taken to differ. Driven by
`native_toolchain_differs.sh`, which builds the modules (`TcPure`, `TcExt` with a private `@[extern]`, `TcPlain`, a
same-name `TcPure` with an `@[extern]` in `other`), the packs, and runs the cases in processes with different packs and
search paths.
-/
import Lean.PaperLean.NativeLibs
open Lean Lean.PaperLean
def check (label : String) (mod : Name) (file libDir : String) (want : Bool) : IO Unit := do
  let parts ← readModuleDataParts #[file]
  let some (d, _) := parts[0]? | throw <| IO.userError s!"{label}: no data"
  let got ← toolchainModuleVerdict mod d libDir
  unless got == want do throw <| IO.userError s!"{label}: differs {got}, expected {want}"
  IO.println s!"{label}: differs {got}"
def main (args : List String) : IO Unit := do
  let [which, root] := args | throw <| IO.userError "usage"
  let tc := s!"{root}/tc"; let other := s!"{root}/other"; let part := s!"{root}/partial"
  match which with
  | "tc" =>
    check "pure module, complete" `TcPure s!"{tc}/TcPure.olean" tc false
    check "private extern, complete" `TcExt s!"{tc}/TcExt.olean" tc true
    check "private extern, from its IR part" `TcExt s!"{tc}/TcExt.ir.sig" tc true
    check "pure module, from its IR part" `TcPure s!"{tc}/TcPure.ir.sig" tc false
    check "pure non-module, complete" `TcPlain s!"{tc}/TcPlain.olean" tc false
    -- after the verdict for the name was kept: a same-name artifact that no pack serves
    check "same-name artifact, not packed" `TcPure s!"{root}/unpacked/TcPure.olean" tc true
    check "same-name artifact of another directory, not packed here" `TcPure s!"{other}/TcPure.olean" tc true
    -- the search path does not take part
    searchPathRef.set [⟨other⟩]
    check "pure module, search path changed" `TcPure s!"{tc}/TcPure.olean" tc false
    check "toolchain directory other than the pack's" `TcPure s!"{tc}/TcPure.olean" other true
  | "other" =>
    check "same-name artifact, the toolchain's directory elsewhere" `TcPure s!"{other}/TcPure.olean" tc true
    check "same-name artifact, its own directory" `TcPure s!"{other}/TcPure.olean" other true
  | "partial" =>
    check "pure module without .olean.private" `TcPure s!"{part}/TcPure.olean" part true
    check "private extern without .olean.private" `TcExt s!"{part}/TcExt.olean" part true
    check "pure non-module, complete (control)" `TcPlain s!"{part}/TcPlain.olean" part false
  | _ => throw <| IO.userError "unknown case"
  IO.println s!"{which}: done"
