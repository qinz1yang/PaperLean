import Lean
import LeanExport.Parse

open Lean Meta

/-!
Locate projection-heavy proof terms in a freshly checked Stock object.
The optional Stock export supplies binder annotations for alias comparisons.
Only the imported object determines candidate sites and declaration ranges.
No declaration from the export is added to the environment.
-/
namespace AnalyzeNanoda

partial def peel (e : Expr) : Expr :=
  match e with
  | .lam _ _ b _ | .letE _ _ _ b _ | .mdata _ b => peel b
  | _ => e

def large (e : Expr) : Bool :=
  (e.find? fun t => match t with
    | .lit (.natVal n) => n >= 4096
    | _ => false).isSome

def recursor (env : Environment) (e : Expr) : Bool :=
  e.getUsedConstants.any fun n => match env.find? n with
    | some (.recInfo _) | some (.quotInfo _) => true
    | _ => false

def boundary (env : Environment) (ty : Expr) : Bool := Id.run do
  unless large ty do return false
  return (ty.find? fun t => Id.run do
    unless t.isApp && large t do return false
    let some n := t.getAppFn.constName? | return false
    match env.find? n with
    | some (.recInfo _) => return true
    | some (.defnInfo d) => return recursor env d.value && t.getAppArgs.any large
    | _ => return false).isSome

def cost (env : Environment) (e : Expr) : Option (Name × String) := do
  let n ← e.getAppFn.constName?
  let .defnInfo c ← env.find? n | none
  if (large c.value || large e) && recursor env c.value then
    return (n, "large recursor major")
  let .regular h := c.hints | none
  guard (h >= 16)
  -- A finite product enumeration supplied to a higher order operation.
  guard (c.value.getUsedConstants.contains `instFintypeProd)
  return (n, s!"finite product enumeration, height {h}")

def projected (env : Environment) (t : Expr) : Option (Name × String) := do
  let f := t.getAppFn
  if let .proj _ _ b := f then return ← cost env b
  let n ← f.constName?
  let .defnInfo c ← env.find? n | none
  guard (peel c.value).isProj
  t.getAppArgs.findSome? (cost env)

def findRisk (env : Environment) (e : Expr) : Option (Name × String) := do
  let hit ← e.find? fun t => t.isApp && (projected env t).isSome
  projected env hit

def uses (e : Expr) (n : Name) : Bool := (e.find? (·.isConstOf n)).isSome

def facts (env : Environment) (v : Expr) (n : Name) : Array Name :=
  v.getUsedConstants.filter fun q => match env.find? q with
    | some (.thmInfo h) => uses h.type n
    | _ => false

def fieldValue (env : Environment) (e : Expr) : Option (Expr × Bool) := do
  let n ← e.getAppFn.constName?
  let .defnInfo proj ← env.find? n | none
  let .proj _ i _ := peel proj.value | none
  guard e.isApp
  let major := e.appArg!
  let q ← major.getAppFn.constName?
  let .defnInfo d ← env.find? q | none
  let ctor := (mkAppN d.value major.getAppArgs).headBeta
  let k ← ctor.getAppFn.constName?
  let .ctorInfo c ← env.find? k | none
  let args := ctor.getAppArgs
  let val ← args[c.numParams + i]?
  let heavy := (args.eraseIdx! (c.numParams + i)).any (boundary env)
  return (val, heavy)

def splitField (env : Environment) (ty : Expr) : Option Name := do
  let mut t := ty
  let mut vars := #[]
  while t.isForall do
    vars := vars.push t.bindingName!
    t := t.bindingBody!
  guard (t.isAppOfArity ``Eq 3)
  let lhs := t.appFn!.appArg!
  let rhs := t.appArg!
  guard (lhs.isApp && rhs.isApp && lhs != rhs && lhs.getAppFn == rhs.getAppFn)
  let (a, x) ← fieldValue env lhs
  let (b, y) ← fieldValue env rhs
  guard ((x || y) && a == b && a.isBVar)
  vars.reverse[a.bvarIdx!]?

def classify (env : Environment) (d : TheoremVal) : Option (String × Name × String) := do
  let body := peel d.value
  let b := if body.isAppOfArity ``id 2 then body.appArg! else body
  if b.isAppOf ``Eq.refl || b.isAppOf ``rfl then
    let k ← splitField env d.type
    return ("field", k, "common field, distinct receivers with a deep sibling")
  if b.isAppOf ``Eq.mpr || b.isAppOf ``Eq.mp then
    let someTy ← b.getAppArgs[1]?
    let (n, why) ← findRisk env someTy
    let q ← b.appArg!.getAppFn.constName?
    let .thmInfo h ← env.find? q | none
    guard (uses h.type n)
    guard ((facts env b n).size >= 2)
    return ("transport", n, why)
  guard (b.isAppOf ``congrArg || b.isAppOf ``funext)
  let ca ← b.find? fun a => a.isAppOfArity ``congrArg 6 && a.appFn!.appArg!.isLambda &&
    (projected env (peel a.appFn!.appArg!)).isSome
  let g := peel ca.appFn!.appArg!
  let (n, why) ← projected env g
  guard (g.getAppArgs.any fun a => uses a n && a.hasLooseBVar 0)
  if uses d.type n then return ("direct", n, why)
  guard (body.isAppOf ``id)
  return ("delta", n, why)

/-- For a definitional alias, compare the beta-reduced congruence endpoints
with one unfolding of the equation. Test annotations as well as alpha equality. -/
def sameExpansion (env : Environment) (dag : LeanExport.ExportedEnv) (d : TheoremVal) : Bool := Id.run do
  let h := dag.constMap[d.name]?.bind fun c => c.value? (allowOpaque := true)
  let body := peel (h.getD d.value)
  unless body.isAppOfArity ``id 2 do return false
  let target := body.appFn!.appArg!
  let p := body.appArg!
  unless target.isAppOfArity ``Eq 3 && p.isAppOfArity ``congrArg 6 do return false
  let a := p.getAppArgs
  for (x, y) in [(target.appFn!.appArg!, a[2]!), (target.appArg!, a[3]!)] do
    let .const q levels := x.getAppFn | return false
    let some (.defnInfo c) := dag.constMap[q]? <|> env.find? q | return false
    let v := c.value.instantiateLevelParams c.levelParams levels
    let actual := (mkApp a[4]! y).headBeta
    let expected := (mkAppN v x.getAppArgs).headBeta
    unless actual.equal expected do return false
  return true

private def readExport (file : String) : IO LeanExport.ExportedEnv := do
  if file == "-" then return default
  IO.FS.withFile file .read fun stream => LeanExport.parseStream (.ofHandle stream)

def analyze (mods : Array Name) (file : String) : MetaM Unit := do
  let env ← getEnv
  -- Large exports can contain many unrelated declarations. Only the delta rule
  -- needs binder annotations, so read the export at most once, on first use.
  let mut dag? : Option LeanExport.ExportedEnv := none
  for mod in mods do
    let some i := env.header.moduleNames.idxOf? mod | throwError "missing module {mod}"
    let mut thms := 0
    let mut defs := 0
    let mut hits := #[]
    let mut matched := #[]
    let mut holes := #[]
    for ci in env.header.moduleData[i]!.constants do
      let mut kind := ""
      let mut n := Name.anonymous
      let mut why := ""
      match ci with
      | .thmInfo d =>
        thms := thms + 1
        if d.value.hasSorry then holes := holes.push d.name.toString
        if let some (k, op, r) := classify env d then
          kind := k
          if k == "delta" then
            let dag ← match dag? with
              | some dag => pure dag
              | none => readExport file
            dag? := some dag
            if sameExpansion env dag d then
              matched := matched.push d.name.toString
              kind := ""
          n := op
          why := r
      | .defnInfo d =>
        defs := defs + 1
        if d.value.hasSorry then holes := holes.push d.name.toString
      | _ => continue
      if boundary env ci.type then
        kind := "boundary"
        why := "large recursion in a protected type"
      if kind.isEmpty then continue
      let some r ← findDeclarationRanges? ci.name | throwError "no positions for {ci.name}"
      let aux := facts env (ci.value? (allowOpaque := true)).get! n
      hits := hits.push <| Json.mkObj [
        ("decl", toJson ci.name.toString), ("kind", toJson kind), ("reason", toJson why),
        ("line", toJson r.selectionRange.pos.line), ("col", toJson r.selectionRange.pos.column),
        ("endLine", toJson r.range.endPos.line), ("endCol", toJson r.range.endPos.column),
        ("op", toJson (privateToUserName n).toString), ("facts", toJson (aux.map (·.toString)))]
    IO.println <| Json.compress <| Json.mkObj [("module", toJson mod.toString),
      ("theorems", toJson thms), ("definitions", toJson defs), ("holes", toJson holes),
      ("matched", toJson matched), ("hits", toJson hits)]

end AnalyzeNanoda

/-- Bind the requested module to a fresh object even when it lives outside
its package tree. The ordinary import path still resolves its dependencies. -/
private def artifacts (file : System.FilePath) : IO ImportArtifacts := do
  let server := OLeanLevel.server.adjustFileName file
  let priv := OLeanLevel.private.adjustFileName file
  let sig := file.withExtension "ir.sig"
  let ir := file.withExtension "ir"
  let split ← server.pathExists
  unless (← priv.pathExists) == split && (← sig.pathExists) == split && (← ir.pathExists) == split do
    throw <| IO.userError "incomplete Stock module artifacts"
  return if split then .ofArrays #[#[file, server, priv], #[sig, ir]] else .ofArrays #[#[file]]

def main (args : List String) : IO UInt32 := do
  let (file, names, arts) ← match args with
    | ["--object", path, file, name] =>
      pure (file, [name], ({} : NameMap ImportArtifacts).insert name.toName (← artifacts path))
    | file :: name :: rest =>
      if file == "--object" then throw <| IO.userError "invalid --object arguments"
      pure (file, name :: rest, {})
    | _ =>
      IO.println "Usage: pl-analyze-nanoda [--object FILE.olean] EXPORT|- MODULE [MODULE ...]"
      return if args == ["--help"] then 0 else 2
  let root ← match ← IO.getEnv "LEAN_SYSROOT" with
    | some root => pure (System.FilePath.mk root)
    | none => getBuildDir
  initSearchPath root
  let mods := names.toArray.map (·.toName)
  let env ← importModules (mods.map fun module => {module}) {} (level := .private) (arts := arts)
  discard <| (AnalyzeNanoda.analyze mods file).toIO { fileName := "", fileMap := default } { env }
  return 0
