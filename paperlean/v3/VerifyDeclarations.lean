/-
Copyright (c) 2026 PaperLean contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean.Environment
import Lean.Util.Sorry
import Lean.Util.ForEachExpr

open Lean

/-! Compare the actual kernel declarations written by the three checked builds.
No import, elaboration or evaluation of project code takes place in this process. -/

private def readDeclarations (file : System.FilePath) : IO ModuleData := do
  let server := OLeanLevel.server.adjustFileName file
  let priv := OLeanLevel.private.adjustFileName file
  let files := if ← server.pathExists then #[file, server, priv] else #[file]
  let parts ← readModuleDataParts files
  let some (mod, _) := parts.back? | throw <| IO.userError "empty object"
  -- In a 'module' file the public part can hide theorem bodies. The final
  -- private part subsumes all declarations, including non-exported ones.
  unless parts.size == (if mod.isModule then 3 else 1) do
    throw <| IO.userError "incomplete module object"
  return mod

/-- Lean's exporter shares alpha-equivalent terms and keeps the first binder
spelling. A project export can therefore expose a kernel divergence hidden
when the module's own roots are exported alone. Find earlier witnesses in
the checked import closure without exporting the entire environment. -/
private def contextRoots (target : ModuleData) (imports : Array System.FilePath) :
    IO (Array String) := do
  let binders ← IO.mkRef ({} : ExprMap Name)
  for c in target.constants do
    if c.isUnsafe then continue
    for e in #[c.type] ++ (c.value? true).toArray do
      e.forEach fun t => do
        -- Focus on open functions supplied to a higher-order application.
        if !t.isApp then return
        let f := t.appArg!
        if f.isLambda && f.hasLooseBVars && f.bindingBody!.hasLooseBVar 0 then
          binders.modify (·.insert f f.bindingName!)
  let names ← binders.get
  if names.isEmpty then return #[]
  let witness (t : Expr) : Bool :=
    t.isLambda && names[t]?.any (· != t.bindingName!)
  let mut roots := #[]
  for path in imports do
    for c in (← readDeclarations path).constants do
      if c.isUnsafe || c.isAxiom || (privateToUserName c.name).isInternal then continue
      if (c.type.find? witness).isSome || (c.value? true).any (fun v => (v.find? witness).isSome) then
        roots := roots.push c.name.toString
  return roots

/-- Count occurrences in the expanded expression, memoizing shared subterms. -/
private partial def countSorry (e : Expr) : StateM (ExprMap Nat) Nat := do
  if let some n := (← get)[e]? then return n
  let n ← match e with
    | .const name _ => pure (if name == ``sorryAx then 1 else 0)
    | .app f x | .lam _ f x _ | .forallE _ f x _ =>
      pure ((← countSorry f) + (← countSorry x))
    | .letE _ t v b _ => pure ((← countSorry t) + (← countSorry v) + (← countSorry b))
    | .proj _ _ x | .mdata _ x => countSorry x
    | _ => pure 0
  modify (·.insert e n)
  return n

private def checkSorry (side : String) (name : Name) (before : Option Expr) (after : Expr) :
    IO Unit := do
  if !after.hasSorry then return
  let prior : Nat := before.map (fun e => (countSorry e).run' {}) |>.getD 0
  let actual : Nat := (countSorry after).run' {}
  if actual > prior then
    throw <| IO.userError s!"{side}: added sorryAx in {name}"

/-- Re-elaboration can create or remove internal proof lemmas. Strip only the
private module prefix before classifying names, so named private theorems are
checked too. All generated declarations still undergo the sorryAx guard. -/
private def namedTheorem (c : ConstantInfo) : Bool :=
  c.isTheorem && !(privateToUserName c.name).isInternal

private def check (side : String) (original : ModuleData) (candidate : ModuleData)
    (workerBaseline : Bool) :
    IO Nat := do
  unless candidate.isModule == original.isModule do
    throw <| IO.userError s!"{side}: changed module mode"
  let mut decls : NameMap ConstantInfo := {}
  let mut expected := 0
  for c in original.constants do
    decls := decls.insert c.name c
    if namedTheorem c then expected := expected + 1
  let mut found := 0
  for c in candidate.constants do
    let prior := decls.find? c.name
    if namedTheorem c then
      let some old := prior | throw <| IO.userError s!"{side}: unexpected theorem {c.name}"
      unless old.isTheorem && old.levelParams == c.levelParams &&
          (workerBaseline || old.type.equal c.type) do
        throw <| IO.userError s!"{side}: changed theorem type {c.name}"
      found := found + 1
    if c.isAxiom && !prior.any (·.isAxiom) then
      throw <| IO.userError s!"{side}: added axiom {c.name}"
    checkSorry side c.name (prior.map (·.type)) c.type
    if let some value := c.value? true then
      checkSorry side c.name (prior.bind (·.value? true)) value
  unless expected == found do
    throw <| IO.userError s!"{side}: expected {expected} named theorems, found {found}"
  return found

def main (args : List String) : IO Unit := do
  if let ["--context-roots", stock] := args then
    let input ← (← IO.getStdin).readToEnd
    let paths ← IO.ofExcept <| (Json.parse input >>= fromJson? (α := Array System.FilePath))
    let roots ← contextRoots (← readDeclarations stock) paths
    IO.println <| Json.compress <| toJson roots
    return
  -- Derive leanexport roots from the checked Stock object. Exporting the
  -- entire environment would include unrelated axioms from dependencies.
  if let ["--export-roots", stock] := args then
    let data ← readDeclarations stock
    let roots := data.constants.filterMap fun c =>
      if c.isUnsafe || (privateToUserName c.name).isInternal then none else some c.name.toString
    IO.println <| Json.compress <| toJson roots
    return
  let workerBaseline := args.head? == some "--worker-baseline"
  let [original, paper, stock] := (if workerBaseline then args.drop 1 else args) |
    throw <| IO.userError "usage: pl-verify-decls [--worker-baseline] ORIGINAL.olean PAPER.olean STOCK.olean\n       pl-verify-decls --export-roots STOCK.olean\n       pl-verify-decls --context-roots STOCK.olean < imports.json"
  let before ← readDeclarations original
  let count ← check "PaperLean" before (← readDeclarations paper) workerBaseline
  discard <| check "Stock" before (← readDeclarations stock) workerBaseline
  let verified := if workerBaseline then "worker_baseline" else "types_unchanged"
  IO.println <| Json.compress <| Json.mkObj [
    ("theorems", toJson count), (verified, toJson true), ("added_axioms", toJson 0), ("added_sorry_ax", toJson 0)]
