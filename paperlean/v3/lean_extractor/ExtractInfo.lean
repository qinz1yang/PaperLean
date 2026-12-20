import BatchFrontendWorker

open Lean Elab Command Frontend Meta PrettyPrinter

namespace PlExtractInfo

private def hasSubstr (s pat : String) : Bool :=
  (s.splitOn pat).length > 1

private def normalizeSingleLine (s : String) : String := Id.run do
  let mut out := ""
  let mut prevSpace := true
  for ch in s.toList do
    if ch == '\n' || ch == '\r' || ch == '\t' || ch == ' ' then
      if !prevSpace then
        out := out.push ' '
        prevSpace := true
    else
      out := out.push ch
      prevSpace := false
  return out.trimAscii.toString

private def isCleanSurfaceText (s : String) : Bool :=
  let t := s.trimAscii.toString
  !t.isEmpty &&
  !t.contains '✝' &&
  !t.contains '⋯' &&
  !t.contains '\n' &&
  !t.contains '\r' &&
  !hasSubstr t "?m." &&
  !hasSubstr t "?u." &&
  !hasSubstr t "?_" &&
  !hasSubstr t "_fvar." &&
  !hasSubstr t "_private." &&
  !hasSubstr t "--"

-- Match the Python splicer's identifier grammar exactly.
private def isSimpleIdent (s : String) : Bool :=
  (s.splitOn ".").all fun part =>
    match part.toList with
    | [] => false
    | c :: cs =>
      (c.isAlpha || c == '_') &&
      cs.all fun d => d.isAlpha || d.isDigit || d == '_' || d == '\''

-- Named arguments use Lean's identifier grammar, including non-ASCII
-- letters and numeric subscripts. Restrict them to one unqualified binder.
private def namedParam? (name : Name) : Option String := do
  let .str .anonymous s := name | none
  let c :: cs := s.toList | none
  guard (c != '_' && isIdFirst c && cs.all isIdRest)
  return s

private def wrapTermForSplice (s : String) : String :=
  let t := s.trimAscii.toString
  if isSimpleIdent t then t else s!"({t})"

private def typeHeadName (e : Expr) : String :=
  match e.consumeMData.getAppFn with
  | .const n _ => n.toString
  | .forallE .. => "Forall"
  | .sort .. => "Sort"
  | .fvar .. => "FVar"
  | _ => "Other"

private def isWhnfFixedType (lctx : LocalContext) (env : Environment) (ty : Expr) : Bool :=
  let ty := ty.consumeMData
  if ty.hasMVar || ty.hasLooseBVars then false
  else
    match ty.getAppFn with
    | .const tn _ =>
      match env.find? tn with
      | some (.inductInfo _) => true
      | _ => false
    | .fvar fid =>
      match lctx.find? fid with
      | some (.cdecl ..) => true
      | _ => false
    | _ => ty.isForall || ty.isSort

private def ppExprClean (e : Expr) (explicitMode : Bool := false)
    (coercionsTypes : Bool := true) (withUniverses : Bool := false) : MetaM String := do
  if e.hasSorry then return ""
  withOptions (fun o =>
    let o := pp.sanitizeNames.set o true
    let o := pp.funBinderTypes.set o true
    let o := pp.coercions.types.set o coercionsTypes
    let o := pp.proofs.set o true
    let o := pp.deepTerms.set o true
    let o := pp.numericTypes.set o true
    let o := pp.structureInstanceTypes.set o true
    let o := pp.explicit.set o explicitMode
    let o := pp.universes.set o withUniverses
    o) do
    let fmt ← PrettyPrinter.ppExpr e
    return normalizeSingleLine (fmt.pretty 10000)

private partial def unwrapCommandIn (stx : Syntax) : Syntax :=
  if stx.getKind == `Lean.Parser.Command.in && stx.getNumArgs >= 3 then
    unwrapCommandIn stx[2]
  else
    stx

private partial def searchDeclValSimple (s : Syntax) : Option Syntax :=
  if s.getKind == `Lean.Parser.Command.declValSimple && s.getNumArgs >= 2 then
    some s[1]
  else
    s.getArgs.findSome? searchDeclValSimple

private partial def findDeclIdSyntax (stx : Syntax) : Option Syntax :=
  if stx.getKind == ``Parser.Command.declId && stx.getNumArgs >= 1 then
    some stx
  else
    stx.getArgs.findSome? findDeclIdSyntax

private def findProofSpanInCmd (rawCmd : Syntax) : Option (String × Syntax × Name × List Name) := do
  let stx := unwrapCommandIn rawCmd
  let decl := if stx.getKind == ``Parser.Command.declaration && stx.getNumArgs >= 2 then
    stx[1]
  else
    stx
  let kind ← match decl.getKind with
    | .str _ "lemma" => some "lemma"
    | k => if k == ``Parser.Command.theorem then some "theorem" else none
  let proof ← searchDeclValSimple decl
  let declId ← findDeclIdSyntax decl
  let (shortName, univs) := expandDeclIdCore declId
  let levels := if univs.isNone then []
    else (univs[1].getArgs.getEvenElems.map (·.getId)).toList
  return (kind, proof, shortName, levels)

private def mentionsLocalLet (lctx : LocalContext) (e : Expr) : Bool :=
  e.hasFVar && (Option.isSome <| e.find? fun sub =>
    match sub with
    | .fvar fid =>
      match lctx.find? fid with
      | some (.ldecl ..) => true
      | _ => false
    | _ => false)

-- Direct syntactic dependencies only. Traversing the local telescope keeps
-- names in binding order and avoids relying on expression hash ordering.
private def localLetDeps (lctx : LocalContext) (ty : Expr) : Array String := Id.run do
  if !ty.hasFVar then return #[]
  let mut names := #[]
  for d in lctx do
    if let .ldecl (nondep := false) .. := d then
      if !d.isImplementationDetail && !d.userName.isAnonymous then
        let used := ty.find? fun sub =>
          match sub with
          | .fvar fid => fid == d.fvarId
          | _ => false
        if used.isSome then names := names.push d.userName.toString
  return names

private def allFVarsInLCtx (lctx : LocalContext) (e : Expr) : Bool :=
  if !e.hasFVar then true
  else Option.isNone <| e.find? fun sub =>
    match sub with
    | .fvar fid => !lctx.contains fid
    | _ => false

-- The outer assignment can expose a term metavariable known only to the
-- local InfoTree, whose assignment in turn uses a subsequently fixed universe.
private def instExpr (finalMctx? : Option MetavarContext) (ci : ContextInfo) (e : Expr) : Expr :=
  let finalMctx := finalMctx?.getD ci.mctx
  let e := (instantiateMVarsCore finalMctx e).1
  let e := if e.hasMVar then (instantiateMVarsCore ci.mctx e).1 else e
  if e.hasMVar then (instantiateMVarsCore finalMctx e).1 else e

private def closedAt (lctx : LocalContext) (levels : List Name) (e : Expr) : Bool :=
  !e.hasMVar && !e.hasLooseBVars && !e.hasSorry && allFVarsInLCtx lctx e &&
  (collectLevelParams {} e).params.all (fun n => levels.contains n)

private def isContainerTacticKind (kind : String) : Bool :=
  kind == "null" ||
  kind == "ident" ||
  kind == "by" ||
  kind == "«;»" ||
  kind == "«]»" ||
  kind == "Lean.cdotTk" ||
  hasSubstr kind "tacticSeq" ||
  hasSubstr kind "byTactic" ||
  hasSubstr kind "cdot" ||
  hasSubstr kind "allGoals" ||
  hasSubstr kind "anyGoals"

private def isAtTacticLineStart (rawBytes : ByteArray) (pStart pos : Nat) : Bool := Id.run do
  if pos < pStart || pos > rawBytes.size then return false
  let mut idx := pos
  while idx > 0 do
    if rawBytes.get! (idx - 1) == 10 then
      break
    idx := idx - 1
  if idx <= pStart then return false
  let prefixStr := String.fromUTF8! (rawBytes.extract idx pos)
  let trimmed := prefixStr.trimAsciiStart.toString
  return trimmed.isEmpty || trimmed == "·" || trimmed == "· " ||
    (trimmed.startsWith "·" && (trimmed.drop 1).toString.trimAscii.toString.isEmpty)

private structure TacticEntry where
  startByte : Nat
  endByte : Nat
  headKind : String
  ci : ContextInfo
  tinfo : TacticInfo
  startsAtLineStart : Bool

private structure TermEntry where
  startByte : Nat
  endByte : Nat
  ci : ContextInfo
  ti : TermInfo

-- A single original token can be elaborated in multiple goals. Do not
-- materialize the first assignment when other uses have a different context.
private def conflictingSpans (entries : Array TermEntry) (finalMctx? : Option MetavarContext) :
    Std.HashSet (Nat × Nat) := Id.run do
  let mut first : Std.HashMap (Nat × Nat) TermEntry := {}
  let mut conflicts : Std.HashSet (Nat × Nat) := {}
  for entry in entries do
    let key := (entry.startByte, entry.endByte)
    if let some prev := first[key]? then
      if prev.ti.lctx.getFVars != entry.ti.lctx.getFVars ||
          instExpr finalMctx? prev.ci prev.ti.expr != instExpr finalMctx? entry.ci entry.ti.expr then
        conflicts := conflicts.insert key
    else
      first := first.insert key entry
  return conflicts

private def findEnclosingTactic (tactics : Array TacticEntry) (sByte eByte : Nat) : Option TacticEntry := Id.run do
  let mut best? : Option TacticEntry := none
  for te in tactics do
    if te.startsAtLineStart && !isContainerTacticKind te.headKind && !te.tinfo.goalsBefore.isEmpty then
      if te.startByte <= sByte && eByte <= te.endByte then
        match best? with
        | none => best? := some te
        | some prev =>
          let curLen := te.endByte - te.startByte
          let prevLen := prev.endByte - prev.startByte
          if curLen < prevLen || (curLen == prevLen && te.startByte > prev.startByte) then
            best? := some te
  return best?

-- The namespace and open declarations on the node are authoritative, even
-- when empty. In particular, a scoped command may already have been popped.
private def coreContext (ci : ContextInfo) : Core.Context :=
  { currNamespace := ci.currNamespace
    openDecls := ci.openDecls
    options := ci.options
    fileName := "<ExtractInfo>"
    fileMap := ci.fileMap }

private def parseTermAt (ci : ContextInfo) (input : String) : Option Syntax :=
  let env := ci.env.setExporting false
  let ctx := Parser.mkInputContext input "<ExtractInfo>"
  let modCtx : Parser.ParserModuleContext :=
    { env, options := ci.options, currNamespace := ci.currNamespace, openDecls := ci.openDecls }
  let parse := Parser.andthenFn Parser.whitespace (Parser.categoryParserFnImpl `term)
  let state := parse.run ctx modCtx (Parser.getTokenTable env) (Parser.mkParserState input)
  if state.allErrors.isEmpty && ctx.atEnd state.pos then some state.stxStack.back else none

private def runMetaAt
    (ci : ContextInfo)
    (mctx : MetavarContext)
    (lctx : LocalContext)
    (x : MetaM α)
    (localInsts? : Option LocalInstances := none) : IO α := do
  let coreAction : CoreM α := do
    let metaAction : MetaM α := do
      let lctxInst ← instantiateLCtxMVars lctx
      match localInsts? with
      | some insts => withLCtx lctxInst insts x
      | none => withLCtx lctxInst #[] <| withNewLocalInstances lctxInst.getFVars 0 x
    Prod.fst <$> metaAction.run { lctx := lctx } { mctx := mctx }
  let (result, finalCore) ← coreAction.toIO (coreContext ci)
    { env := ci.env.setExporting false, ngen := ci.ngen }
  if finalCore.messages.hasErrors then throw (IO.userError "invalid replay")
  return result

private def runTermCheck
    (scope : Command.Scope)
    (ci : ContextInfo)
    (mctx : MetavarContext)
    (lctx : LocalContext)
    (levelNames : List Name)
    (localInsts? : Option LocalInstances)
    (action : TermElabM Bool) : IO Bool := do
  try
    let checkAction : MetaM Bool :=
      Term.TermElabM.run' action
        { declName? := ci.parentDecl?, errToSorry := false,
          isNoncomputableSection := scope.isNoncomputable }
        { levelNames := levelNames }
    runMetaAt ci mctx lctx checkAction localInsts?
  catch _ =>
    return false

private def resolvesHeadToConst
    (ci : ContextInfo) (lctx : LocalContext) (headStr : String) (fnName : Name) : IO Bool := do
  let some stx := parseTermAt ci headStr | return false
  if !stx.isIdent then return false
  -- A global name of the same spelling does not rule out a projection on a
  -- local variable. Reject shadowed prefixes before resolving the constant.
  for d in lctx do
    if !d.userName.isAnonymous && d.userName.isPrefixOf stx.getId then return false
  try
    let action : CoreM Name := Lean.resolveGlobalConstNoOverload stx
    let (n, state) ← action.toIO (coreContext ci) { env := ci.env.setExporting false, ngen := ci.ngen }
    return n == fnName && !state.messages.hasErrors
  catch _ =>
    return false

private def verifyTermAgainst
    (scope : Command.Scope)
    (ci : ContextInfo)
    (mctx : MetavarContext)
    (lctx : LocalContext)
    (levelNames : List Name)
    (surfaceText : String)
    (expectedTy : Expr)
    (targetExpr : Expr)
    (requiredHead? : Option Name := none) : IO Bool := do
  let some stx := parseTermAt ci surfaceText | return false
  if !closedAt lctx levelNames expectedTy || !closedAt lctx levelNames targetExpr then return false
  runTermCheck scope ci mctx lctx levelNames none do
    let elabExpr ← Term.elabTermEnsuringType stx (some expectedTy)
    Term.synthesizeSyntheticMVarsNoPostponing
    let elabExpr ← instantiateMVars elabExpr
    if !closedAt lctx levelNames elabExpr then return false
    -- Proof irrelevance alone cannot distinguish projections. Demand that
    -- both source and splice elaborate with exactly the recorded constant.
    if let some head := requiredHead? then
      let .const name _ := elabExpr.consumeMData.getAppFn | return false
      if name != head then return false
    Meta.check elabExpr
    if !(← isDefEq (← inferType elabExpr) expectedTy) then return false
    withTransparency .instances <| isDefEq elabExpr targetExpr

private def verifyLetInstance
    (scope : Command.Scope)
    (ci : ContextInfo)
    (mctx : MetavarContext)
    (goal : MetavarDecl)
    (levelNames : List Name)
    (tyPP valPP : String)
    (pDom arg : Expr) : IO Bool := do
  let some tyStx := parseTermAt ci s!"({tyPP})" | return false
  let some valStx := parseTermAt ci s!"({valPP})" | return false
  let valid := closedAt goal.lctx levelNames
  if !valid pDom || !valid arg then return false
  runTermCheck scope ci mctx goal.lctx levelNames (some goal.localInstances) do
    let tyExpr ← Term.elabType tyStx
    Term.synthesizeSyntheticMVarsNoPostponing
    let tyExpr ← instantiateMVars tyExpr
    if !valid tyExpr || (← Meta.isClass? tyExpr).isNone then return false
    if !(← withTransparency .instances <| isDefEq tyExpr pDom) then return false
    let valExpr ← Term.elabTermEnsuringType valStx (some tyExpr)
    Term.synthesizeSyntheticMVarsNoPostponing
    let valExpr ← instantiateMVars valExpr
    if !valid valExpr then return false
    Meta.check valExpr
    if !(← withTransparency .instances <| isDefEq valExpr arg) then return false
    -- Ensure the instance being brought into scope is already the instance
    -- selected at the insertion point, even if the inner term shadows it.
    let selected ← instantiateMVars (← Meta.synthInstance tyExpr)
    if !valid selected then return false
    withTransparency .instances <| isDefEq selected arg

private def spliceBytes (rawBytes : ByteArray) (outerS outerE innerS innerE : Nat) (repl : String) : String :=
  let pre := String.fromUTF8! (rawBytes.extract outerS innerS)
  let post := String.fromUTF8! (rawBytes.extract innerE outerE)
  pre ++ repl ++ post

private def verifyHoleInContext
    (scope : Command.Scope)
    (finalMctx? : Option MetavarContext)
    (levelNames : List Name)
    (rawBytes : ByteArray)
    (termEntries : Array TermEntry)
    (enclosingTactic? : Option TacticEntry)
    (pStart pEnd sByte eByte : Nat)
    (repl : String) : IO Bool := do
  let (boundS, boundE) := match enclosingTactic? with
    | some te => (te.startByte, te.endByte)
    | none => (pStart, pEnd)
  let mut candidates : Array TermEntry := #[]
  for entry in termEntries do
    if entry.startByte >= boundS && entry.endByte <= boundE then
      if entry.startByte <= sByte && eByte <= entry.endByte &&
          (entry.startByte < sByte || eByte < entry.endByte) then
        let spanLen := entry.endByte - entry.startByte
        if spanLen <= 600 then
          let origSrc := String.fromUTF8! (rawBytes.extract entry.startByte entry.endByte)
          if !hasSubstr origSrc "?_" && !hasSubstr origSrc "by\n" then
            candidates := candidates.push entry
  let sorted := candidates.qsort fun a b =>
    (a.endByte - a.startByte) > (b.endByte - b.startByte)
  for outer in sorted do
    let outerMctx := finalMctx?.getD outer.ci.mctx
    let outerResolved := instExpr finalMctx? outer.ci outer.ti.expr
    if outerResolved.hasMVar || outerResolved.hasLooseBVars || outerResolved.hasSorry then
      continue
    let outerExpected? ← try
      match outer.ti.expectedType? with
      | some t =>
        let tInst := instExpr finalMctx? outer.ci t
        if tInst.hasMVar || tInst.hasLooseBVars then pure none else pure (some tInst)
      | none =>
        let inferred ← runMetaAt outer.ci outerMctx outer.ti.lctx (inferType outerResolved >>= instantiateMVars)
        if inferred.hasMVar || inferred.hasLooseBVars then pure none else pure (some inferred)
    catch _ => pure none
    let some outerExpected := outerExpected? | continue
    let origSrc := String.fromUTF8! (rawBytes.extract outer.startByte outer.endByte)
    let splicedSrc := spliceBytes rawBytes outer.startByte outer.endByte sByte eByte repl
    if ← verifyTermAgainst scope outer.ci outerMctx outer.ti.lctx levelNames
        origSrc outerExpected outerResolved then
      return ← verifyTermAgainst scope outer.ci outerMctx outer.ti.lctx levelNames
        splicedSrc outerExpected outerResolved
  -- An isolated term check does not establish that the splice is valid.
  return false

-- Obtain the insertion point from the original parser token rather than
-- approximating a Lean identifier with a character scan.
private def leadingHead? (stx : Syntax) (sByte eByte : Nat) : Option Nat := do
  let head := if stx.getKind == `Lean.Parser.Term.app && stx.getNumArgs >= 2 then stx[0] else stx
  guard (head.isIdent || head.getKind == `Lean.Parser.Term.proj)
  let start ← head.getPos?
  let stop ← head.getTailPos?
  guard (start.byteIdx == sByte && sByte < stop.byteIdx && stop.byteIdx <= eByte)
  return stop.byteIdx

-- Some section universes have no user spelling. Accept the parameters of
-- the elaborated declaration and those of its original local telescope.
private def localLevels (levels : List Name) (lctx : LocalContext) : List Name := Id.run do
  let mut names := levels
  for d in lctx do
    for n in (collectLevelParams {} d.type).params do
      if !names.contains n then names := n :: names
  return names

-- Preserve the actual selected constructor even if ordinary delaboration
-- elides it. Infer its type arguments from the expected class annotation.
private def instanceSpelling (env : Environment) (arg : Expr) : String := Id.run do
  let arg := arg.consumeMData
  let .const name us := arg.getAppFn | return ""
  let some decl := env.find? name | return ""
  if name.hasMacroScopes || isPrivateName name || decl.levelParams.length != us.length then
    return ""
  let mut ty := decl.instantiateTypeLevelParams us
  let mut result := s!"@_root_.{name}"
  for a in arg.getAppArgs do
    let .forallE _ _ body bi := ty | return ""
    result := result ++ (if bi == .instImplicit then " inferInstance" else " _")
    ty := body.instantiate1 a
  return result

-- Relate the domain of a later argument to its actual type. In a telescope
--   (x : A) {f : A → B} (p : P (f x))
-- the evidence may have type P (t x) where the inferred f is a pointwise
-- operation. Abstract the earlier local from the more direct spelling. A
-- match at one point alone is insufficient, so check the entire function.
private def alignedArgument? (prior : Array Expr) (fn fnTy expected actual : Expr) :
    MetaM (Option Expr) := do
  let .forallE _ domain _ _ := fnTy.consumeMData | return none
  let fn := fn.consumeMData
  if !fn.isApp then return none
  let expected := expected.consumeMData
  let actual := actual.consumeMData
  if expected.getAppFn != actual.getAppFn then return none
  let formalArgs := expected.getAppArgs
  let actualArgs := actual.getAppArgs
  if formalArgs.size != actualArgs.size then return none
  for i in [:formalArgs.size] do
    let formal := formalArgs[i]!.consumeMData
    let .app head point := formal | continue
    if head.consumeMData != fn then continue
    let point := point.consumeMData
    if !point.isFVar || !prior.contains point then continue
    let body := actualArgs[i]!.consumeMData
    if body == formal || body.hasLooseBVars || body.hasMVar || body.hasSorry then continue
    let abstracted := body.abstract #[point]
    if !abstracted.hasLooseBVars then continue
    let result := Expr.lam `x domain abstracted .default
    if !result.hasLooseBVars && (← isDefEq result fn) then return some result
  return none

-- Hash sets in the tree walk are membership filters only. Order the arrays by
-- source location and use the serialized record to break equal-span ties.
private structure SpanItem where
  startByte : Nat
  endByte : Nat
  value : Json

private def spanItem (s e : Nat) (fields : List (String × Json)) : SpanItem :=
  ⟨s, e, Json.mkObj (("span", toJson #[s, e]) :: fields)⟩

private def sourceOrdered (items : Array SpanItem) : Json :=
  let sorted := items.qsort fun a b =>
    a.startByte < b.startByte ||
    (a.startByte == b.startByte &&
      (a.endByte < b.endByte ||
       (a.endByte == b.endByte && a.value.compress < b.value.compress)))
  Json.arr (sorted.map (·.value))

private structure InstanceWitness where
  startByte : Nat
  endByte : Nat
  typePP : String
  type : Expr
  value : Expr

-- Use the selected dictionaries, including implicit arguments omitted by
-- delaboration. Only dictionaries introduced in the same telescope compete.
private def instanceDependencies (all : Array InstanceWitness) : Json := Id.run do
  let mut bySpan : Std.HashMap (Nat × Nat) (Array InstanceWitness) := {}
  for x in all do
    let k := (x.startByte, x.endByte)
    bySpan := bySpan.alter k (fun group => some ((group.getD #[]).push x))
  let mut edges := #[]
  for x in all do
    let mut deps := #[]
    for y in bySpan.getD (x.startByte, x.endByte) #[] do
      if x.typePP == y.typePP then continue
      if x.value == y.value then continue
      if (x.type.find? (· == y.value)).isSome || (x.value.find? (· == y.value)).isSome then
        if !deps.contains y.typePP then deps := deps.push y.typePP
    if !deps.isEmpty then
      edges := edges.push <| Json.mkObj [
        ("in_tactic_span", toJson #[x.startByte, x.endByte]),
        ("type_pp", toJson x.typePP),
        ("depends_on_types", toJson (deps.qsort (· < ·)))]
  return Json.arr (edges.qsort fun a b => a.compress < b.compress)

-- A compact, replayed closing proof can expose new higher-order implicit
-- arguments on every re-extraction. Only treat the enclosing tactic as normal
-- form when the entire multiline spelling is reproducible from the solved
-- goal. Ordinary applications, holes and instance witnesses remain eligible.
private abbrev ExactCache := IO.Ref (Std.HashMap (Nat × Nat) Bool)

private def isCompactExact (raw : ByteArray) (te : TacticEntry) : IO Bool := do
  let src := String.fromUTF8! (raw.extract te.startByte te.endByte)
  unless src.startsWith "exact (" && src.contains '\n' do return false
  let some g := te.tinfo.goalsBefore.head? | return false
  let some goal := te.tinfo.mctxBefore.findDecl? g | return false
  let m := te.tinfo.mctxAfter
  let proof := (instantiateMVarsCore m (.mvar g)).1
  if proof.hasMVar || proof.hasLooseBVars || proof.hasSorry then return false
  let term ← try
    runMetaAt te.ci m goal.lctx (localInsts? := some goal.localInstances) do
      withOptions (fun o =>
        let o := pp.sanitizeNames.set o true
        let o := pp.privateNames.set o false
        let o := pp.proofs.set o true
        let o := pp.deepTerms.set o true
        let o := pp.maxSteps.set o 30000
        let o := pp.funBinderTypes.set o true
        let o := pp.letVarTypes.set o true
        let o := pp.piBinderNames.hygienic.set o false
        let o := pp.explicit.set o false
        let o := pp.universes.set o false
        let o := pp.analyze.set o false
        let o := pp.notation.set o true
        let o := pp.motives.all.set o false
        pp.coercions.types.set o true) do
        return (← PrettyPrinter.ppExpr proof).pretty 100
  catch _ => return false
  let mut line := te.startByte
  while line > 0 && raw[line - 1]! != 10 do line := line - 1
  let mut col := line
  while col < te.startByte && raw[col]! == 32 do col := col + 1
  let indent := String.ofList (List.replicate (col - line + 4) ' ')
  return src == "exact (" ++ term.replace "\n" ("\n" ++ indent) ++ ")"

private def insideCompactExact (cache : ExactCache) (tactics : Array TacticEntry)
    (raw : ByteArray) (s e : Nat) : IO Bool := do
  for te in tactics do
    if te.startByte > s || e > te.endByte then continue
    let stx := te.tinfo.stx
    if stx.getKind != ``Parser.Tactic.exact || stx[1].getKind != ``Parser.Term.paren then continue
    let key := (te.startByte, te.endByte)
    if let some result := (← cache.get).get? key then
      if result then return true
    else
      let result ← isCompactExact raw te
      cache.modify (·.insert key result)
      if result then return true
  return false

private def inspectImplicitApp
    (exactCache : ExactCache)
    (witnesses : IO.Ref (Array InstanceWitness))
    (scope : Command.Scope)
    (finalMctx? : Option MetavarContext)
    (levelNames : List Name)
    (rawBytes : ByteArray)
    (tactics : Array TacticEntry)
    (ci : ContextInfo)
    (ti : TermInfo)
    (sByte eByte : Nat) : IO (Option SpanItem) := do
  let mctx := finalMctx?.getD ci.mctx
  let e := (instExpr finalMctx? ci ti.expr).consumeMData
  if e.hasMVar || e.hasLooseBVars || e.hasSorry then return none
  let fn := e.getAppFn
  let .const fnName us := fn | return none
  if us.any (·.hasMVar) then return none
  let args := e.getAppArgs
  if args.isEmpty then return none
  let some cinfo := ci.env.find? fnName | return none
  if us.length != cinfo.levelParams.length then return none
  let fnType := cinfo.instantiateTypeLevelParams us
  let headEnd? := leadingHead? ti.stx sByte eByte
  let rawCandidates? ← try
    runMetaAt ci mctx ti.lctx do
      let mut curTy := fnType
      let mut candNamed : Array (String × Expr × Expr) := #[]
      let mut candInsts : Array (Expr × Expr) := #[]
      let mut prior : Array Expr := #[]
      let mut aligned : Array (String × Expr) := #[]
      for i in [:args.size] do
        let arg := args[i]!
        let stepTy ← if curTy.isForall then pure curTy else whnf curTy
        match stepTy with
        | .forallE pName pDom pBody bInfo =>
          let pDomInst ← instantiateMVars pDom
          let argInst ← instantiateMVars arg
          if bInfo == .instImplicit then
            if mentionsLocalLet ti.lctx pDomInst &&
                !pDomInst.hasMVar && !pDomInst.hasLooseBVars &&
                !argInst.hasMVar && !argInst.hasLooseBVars && !argInst.hasSorry then
              candInsts := candInsts.push (pDomInst, argInst)
          else if (bInfo == .implicit || bInfo == .strictImplicit) &&
              headEnd?.isSome && !pName.hasMacroScopes then
            if !pDomInst.hasMVar && !pDomInst.hasLooseBVars &&
                !argInst.hasMVar && !argInst.hasLooseBVars && !argInst.hasSorry then
              let isFunction ← try pure (← whnf pDomInst).isForall catch _ => pure false
              if isFunction then
                if let some pStr := namedParam? pName then
                  candNamed := candNamed.push (pStr, pDomInst, argInst)
          else if bInfo == .default then
            if !prior.isEmpty && !candNamed.isEmpty && pDomInst.isApp then
              let actual? ← try
                pure (some (← instantiateMVars (← inferType argInst)))
              catch _ => pure none
              if let some actual := actual? then
                for (p, ty, f) in candNamed do
                  if aligned.any (fun pair => pair.1 == p) then continue
                  let alt? ← try alignedArgument? prior f ty pDomInst actual catch _ => pure none
                  if let some alt := alt? then aligned := aligned.push (p, alt)
            if argInst.consumeMData.isFVar then prior := prior.push argInst.consumeMData
          curTy := pBody.instantiate1 argInst
        | _ => break
      if candInsts.isEmpty && candNamed.isEmpty then return none
      let expectedAppTy ← match ti.expectedType? with
        | some t =>
          let tInst := instExpr finalMctx? ci t
          if tInst.hasMVar || tInst.hasLooseBVars then inferType e >>= instantiateMVars else pure tInst
        | none => inferType e >>= instantiateMVars
      return some (candInsts, candNamed, aligned, expectedAppTy)
  catch _ => pure none

  let some (candInsts, candNamed, aligned, expectedAppTy) := rawCandidates? | return none
  let levelNames := localLevels levelNames ti.lctx

  let tacticGoal? : Option (TacticEntry × MetavarDecl) := do
    guard (!candInsts.isEmpty)
    let te ← findEnclosingTactic tactics sByte eByte
    let gid ← te.tinfo.goalsBefore.head?
    let goal ← te.tinfo.mctxBefore.findDecl? gid
    return (te, goal)

  -- 1. Verify each `mentions_local_let` instance candidate in the tactic line's LocalContext
  let mut verifiedInsts : Array Json := #[]
  let mut rejectedInstCount : Nat := 0
  for (pDom, arg) in candInsts do
    let mut accepted := false
    let mut reason := "no tactic context"
    if let some (te, goal) := tacticGoal? then
      let tacticLctx := goal.lctx
      let tacticMctx := finalMctx?.getD te.tinfo.mctxBefore
      reason := "out of scope"
      if allFVarsInLCtx tacticLctx pDom && allFVarsInLCtx tacticLctx arg then
        reason := "instance delaboration failed"
        let ppTries? ← try
          runMetaAt te.ci tacticMctx tacticLctx (localInsts? := some goal.localInstances) do
            let tyPP0 ← ppExprClean pDom false false false
            let tyPP1 ← ppExprClean pDom false true false
            let valReg ← ppExprClean arg false true false
            let valRegNoCoe ← ppExprClean arg false false false
            let valExp ← try ppExprClean arg true true false catch _ => pure ""
            let valHead := instanceSpelling te.ci.env arg
            return some ([tyPP0, tyPP1].eraseDups, [valHead, valReg, valRegNoCoe, valExp].eraseDups)
        catch _ => pure none
        if let some (tyPPs, valPPs) := ppTries? then
          reason := s!"type={(tyPPs.headD "").take 96} value={(valPPs.headD "").take 120}"
          for tyPP in tyPPs do
            if accepted then break
            if !isCleanSurfaceText tyPP || tyPP.length > 240 then continue
            for valPP in valPPs do
              if accepted then break
              if !isCleanSurfaceText valPP || valPP.length > 360 then continue
              let ok ← verifyLetInstance scope te.ci tacticMctx goal levelNames tyPP valPP pDom arg
              if ok then
                witnesses.modify (·.push ⟨te.startByte, te.endByte, tyPP, pDom, arg⟩)
                verifiedInsts := verifiedInsts.push <| Json.mkObj [
                  ("in_tactic_span", toJson #[te.startByte, te.endByte]),
                  ("type_pp", toJson tyPP),
                  ("val_pp", toJson valPP),
                  ("mentions_local_let", toJson true)
                ]
                accepted := true
    if !accepted then
      IO.eprintln s!"[ExtractInfo] rejected instance {fnName} {sByte}-{eByte} {reason}"
      rejectedInstCount := rejectedInstCount + 1

  -- 2. Verify each named implicit function argument at `ti.lctx` and in the spliced application
  let mut verifiedNamed : Array (String × String) := #[]
  let seg := String.fromUTF8! (rawBytes.extract sByte eByte)
  if !candNamed.isEmpty && seg.length <= 600 && !hasSubstr seg "?_" && !hasSubstr seg "by\n" &&
      !(← insideCompactExact exactCache tactics rawBytes sByte eByte) then
    if let some headEnd := headEnd? then
      let headStr := String.fromUTF8! (rawBytes.extract sByte headEnd)
      let tailStr := String.fromUTF8! (rawBytes.extract headEnd eByte)
      let isField := match fnName with
        | .str _ field => headStr.endsWith ("." ++ field)
        | _ => false
      -- The original TermInfo is authoritative. Re-elaborating its isolated
      -- spelling may require a surrounding expected type absent from the span.
      if isField || (← resolvesHeadToConst ci ti.lctx headStr fnName) then
        let mut accArgs := ""
        for (pStr, pDom, arg) in candNamed do
          if hasSubstr seg s!"({pStr} :=" then continue
          let mut reason := "no clean spelling"
          let valTries? ← try
            runMetaAt ci mctx ti.lctx do
              let v1 ← ppExprClean arg false true false
              let v2 ← ppExprClean arg false false false
              if let some (_, alt) := aligned.find? (fun pair => pair.1 == pStr) then
                let v ← try ppExprClean alt false false false catch _ => pure ""
                if v.length <= v2.length + 32 then return some [v, v2, v1].eraseDups
              return some [v2, v1].eraseDups
          catch _ => pure none
          if let some valPPs := valTries? then
            for valPP in valPPs do
              if !isCleanSurfaceText valPP || valPP.length > 200 then continue
              reason := s!"argument check: {valPP.take 96}"
              if !(← verifyTermAgainst scope ci mctx ti.lctx levelNames s!"({valPP})" pDom arg) then
                continue
              let trialArgs := accArgs ++ s!" ({pStr} := ({valPP}))"
              let trialSeg := headStr ++ trialArgs ++ tailStr
              reason := s!"application check: {valPP.take 96}"
              if ← verifyTermAgainst scope ci mctx ti.lctx levelNames trialSeg expectedAppTy e (some fnName) then
                accArgs := trialArgs
                verifiedNamed := verifiedNamed.push (pStr, valPP)
                reason := ""
                break
          if !reason.isEmpty then
            IO.eprintln s!"[ExtractInfo] rejected argument {fnName}.{pStr} {sByte}-{eByte} {reason}"

  let namedJsons : Array Json := verifiedNamed.map fun (pStr, valPP) =>
    Json.mkObj [("param", toJson pStr), ("val_pp", toJson valPP)]

  let rejectedNamed := candNamed.filterMap fun (p, _, _) =>
    if verifiedNamed.any (fun pair => pair.1 == p) || hasSubstr seg s!"({p} :=" then none
    else some p
  let safe := !namedJsons.isEmpty || !verifiedInsts.isEmpty
  if !safe && rejectedInstCount == 0 && rejectedNamed.isEmpty then return none
  for _ in [:rejectedInstCount] do
    verifiedInsts := verifiedInsts.push <| Json.mkObj [
      ("type_pp", toJson ""), ("val_pp", toJson ""), ("mentions_local_let", toJson true)]

  -- The splicer consumes only the individually checked arguments. Avoid
  -- fully expanding the complete application and its implicit proof tree.
  let headFields := if namedJsons.isEmpty then []
    else [("head_end", toJson (headEnd?.getD eByte))]
  return some <| spanItem sByte eByte <| headFields ++ [
    ("fn_name", toJson fnName.toString),
    ("explicit_app_pp", toJson ""),
    ("named_args", Json.arr namedJsons),
    ("rejected_named_args", toJson rejectedNamed),
    ("synthesized_instances", Json.arr verifiedInsts),
    ("safe", toJson safe)
  ]

def batchVisit (rawBytes : ByteArray) (frame : PlBatch.Frame) (wanted : Array String) :
    IO (Array Json) := do
  let fBefore := frame.before
  let fAfter := frame.after
  let stAfter := fAfter.commandState
  let hb0 := frame.hb0
  let hb1 := frame.hb1
  let mut declJsons : Array Json := #[]
  if fAfter.commands.size > fBefore.commands.size then
    let cmd := fAfter.commands.back!
    if let some (kindStr, proofStx, shortName, extraLevels) := findProofSpanInCmd cmd then
      if let (some dStart, some dEnd, some pStart, some pEnd) :=
          (cmd.getPos?, cmd.getTailPos?, proofStx.getPos?, proofStx.getTailPos?) then
        let topScope := stAfter.scopes.head!
        let currNs := topScope.currNamespace
        let fullName := (currNs ++ shortName).toString
        let name := currNs ++ shortName
        let decl? := (stAfter.env.find? name).orElse fun _ =>
          stAfter.env.find? (mkPrivateName stAfter.env name)
        let declLevels := decl?.map (·.levelParams) |>.getD []
        let levelNames := (declLevels ++ extraLevels ++ topScope.levelNames).eraseDups
        let scopeOpts := topScope.opts
        let hbUsed := (hb1 - hb0) / 1000
        let isBy := proofStx.getKind == ``Parser.Term.byTactic
        let infoSubst := stAfter.infoState.substituteLazy.get
        let cmdTrees := infoSubst.trees.toArray

        -- Pass 1: Collect final unified post-command MetavarContext, TacticEntries, and TermEntries
        let bestTacMctxRef ← IO.mkRef (none : Option (Nat × MetavarContext))
        let bestCtxMctxRef ← IO.mkRef (none : Option (Nat × MetavarContext))
        let innerHbMaxRef ← IO.mkRef (none : Option Nat)
        let tacticEntriesRef ← IO.mkRef (#[] : Array TacticEntry)
        let seenTacticSpans ← IO.mkRef ({} : Std.HashSet (Nat × Nat))
        let termEntriesRef ← IO.mkRef (#[] : Array TermEntry)

        for (tree : InfoTree) in cmdTrees do
          tree.visitM' (postNode := fun ci info _ => do
            match info with
            | .ofTacticInfo tinfo =>
              if let .original .. := tinfo.stx.getHeadInfo then
                if let (some ts, some te) := (tinfo.stx.getPos?, tinfo.stx.getTailPos?) then
                  if ts.byteIdx >= pStart.byteIdx && te.byteIdx <= pEnd.byteIdx && ts.byteIdx < te.byteIdx then
                    let spanLen := te.byteIdx - ts.byteIdx
                    if (← innerHbMaxRef.get).isNone then
                      innerHbMaxRef.set (some (Core.getMaxHeartbeats ci.options / 1000))
                    bestTacMctxRef.modify fun cur =>
                      match cur with
                      | none => some (spanLen, tinfo.mctxAfter)
                      | some (prevLen, _) =>
                        if spanLen >= prevLen then some (spanLen, tinfo.mctxAfter) else cur
                    let key := (ts.byteIdx, te.byteIdx)
                    if !(← seenTacticSpans.get).contains key then
                      seenTacticSpans.modify (·.insert key)
                      let atStart := isAtTacticLineStart rawBytes pStart.byteIdx ts.byteIdx
                      tacticEntriesRef.modify fun arr => arr.push {
                        startByte := ts.byteIdx
                        endByte := te.byteIdx
                        headKind := tinfo.stx.getKind.toString
                        ci := ci
                        tinfo := tinfo
                        startsAtLineStart := atStart
                      }
            | .ofTermInfo ti =>
              if let .original .. := ti.stx.getHeadInfo then
                if let (some s, some e) := (ti.stx.getPos?, ti.stx.getTailPos?) then
                  if s.byteIdx >= pStart.byteIdx && e.byteIdx <= pEnd.byteIdx && s.byteIdx < e.byteIdx then
                    let spanLen := e.byteIdx - s.byteIdx
                    if (← innerHbMaxRef.get).isNone then
                      innerHbMaxRef.set (some (Core.getMaxHeartbeats ci.options / 1000))
                    bestCtxMctxRef.modify fun cur =>
                      match cur with
                      | none => some (spanLen, ci.mctx)
                      | some (prevLen, _) =>
                        if spanLen >= prevLen then some (spanLen, ci.mctx) else cur
                    termEntriesRef.modify fun arr => arr.push {
                      startByte := s.byteIdx
                      endByte := e.byteIdx
                      ci := ci
                      ti := ti
                    }
            | _ => pure ()
          )

        let bestTacMctx ← bestTacMctxRef.get
        let bestCtxMctx ← bestCtxMctxRef.get
        let finalMctx? : Option MetavarContext :=
          match bestTacMctx, bestCtxMctx with
          | some (tLen, tm), some (eLen, em) =>
            if !isBy && eLen >= tLen then some em else some tm
          | some (_, tm), none => some tm
          | none, some (_, em) => some em
          | none, none => none
        let hbMax := (← innerHbMaxRef.get).getD (Core.getMaxHeartbeats scopeOpts / 1000)
        let tacticEntries ← tacticEntriesRef.get
        let allTerms ← termEntriesRef.get
        let termEntries := allTerms.filter fun entry => !entry.ti.isBinder
        let conflicts := conflictingSpans termEntries finalMctx?

        let tacticsJson := tacticEntries.map fun te =>
          spanItem te.startByte te.endByte [
            ("head_kind", toJson te.headKind),
            ("hb_delta", toJson (0 : Nat)),
            ("goal_mvar_expr_pp", toJson ""),
            ("safe", toJson false)
          ]

        -- Pass 2: Extract & verify holes, implicit apps, and non-whnfFixed binders using finalMctx
        let holesRef ← IO.mkRef (#[] : Array SpanItem)
        let seenHoleSpans ← IO.mkRef ({} : Std.HashSet (Nat × Nat))
        let exactCache ← IO.mkRef ({} : Std.HashMap (Nat × Nat) Bool)
        let appsRef ← IO.mkRef (#[] : Array SpanItem)
        let witnesses ← IO.mkRef (#[] : Array InstanceWitness)
        let seenAppSpans ← IO.mkRef ({} : Std.HashSet (Nat × Nat))
        let bindersRef ← IO.mkRef (#[] : Array SpanItem)
        let fixedLetsRef ← IO.mkRef (#[] : Array SpanItem)
        let seenBinderFVars ← IO.mkRef ({} : Std.HashSet FVarId)

        -- Reuse the original postorder and contexts. A second visit would also
        -- reprocess every synthetic node and recompute all syntax positions.
        for entry in allTerms do
          let ⟨sByte, eByte, ci, ti⟩ := entry
          let key := (sByte, eByte)
          let isUnderscore := eByte == sByte + 1 && rawBytes[sByte]! == 95
          let mctx := finalMctx?.getD ci.mctx

          -- 1. Check original `_` term hole (never binders!)
          if !ti.isBinder && ti.stx.getKind == ``Parser.Term.hole && isUnderscore then
            if !conflicts.contains key && !(← seenHoleSpans.get).contains key then
              seenHoleSpans.modify (·.insert key)
              let resolved := instExpr finalMctx? ci ti.expr
              if !resolved.hasMVar && !resolved.hasLooseBVars && !resolved.hasSorry then
                let expectedTy? ← try
                  match ti.expectedType? with
                  | some t =>
                    let tInst := instExpr finalMctx? ci t
                    if tInst.hasMVar || tInst.hasLooseBVars then
                      let inf ← runMetaAt ci mctx ti.lctx (inferType resolved >>= instantiateMVars)
                      pure (some inf)
                    else
                      pure (some tInst)
                  | none =>
                    let inf ← runMetaAt ci mctx ti.lctx (inferType resolved >>= instantiateMVars)
                    pure (some inf)
                catch _ => pure none
                if let some expectedTy := expectedTy? then
                  if !expectedTy.hasMVar && !expectedTy.hasLooseBVars then
                    let ppTries? ← try
                      runMetaAt ci mctx ti.lctx do
                        let ePP1 ← ppExprClean resolved false true false
                        let ePP2 ← ppExprClean resolved false false false
                        let tPP ← ppExprClean expectedTy false false false
                        pure (some (#[ePP1, ePP2], tPP))
                    catch _ => pure none
                    if let some (ePPs, tPP) := ppTries? then
                      let mut acceptedEPP? : Option String := none
                      for ePP in ePPs.toList.eraseDups do
                        if acceptedEPP?.isSome then break
                        if !isCleanSurfaceText ePP || ePP.length > 160 then continue
                        let repl := wrapTermForSplice ePP
                        let okIso ← verifyTermAgainst topScope ci mctx ti.lctx
                          levelNames repl expectedTy resolved
                        if okIso then
                          let enclosingTac? := findEnclosingTactic tacticEntries sByte eByte
                          let okCtx ← verifyHoleInContext topScope finalMctx?
                            levelNames rawBytes termEntries enclosingTac?
                            pStart.byteIdx pEnd.byteIdx sByte eByte repl
                          if okCtx then
                            acceptedEPP? := some ePP
                      match acceptedEPP? with
                      | some ePP =>
                        holesRef.modify fun arr => arr.push <| spanItem sByte eByte [
                          ("expr_pp", toJson ePP),
                          ("type_pp", toJson (if isCleanSurfaceText tPP then tPP else "")),
                          ("safe", toJson true)
                        ]
                      | none =>
                        let fallbackPP := ePPs.getD 0 ""
                        holesRef.modify fun arr => arr.push <| spanItem sByte eByte [
                          ("expr_pp", toJson (if isCleanSurfaceText fallbackPP then fallbackPP else "")),
                          ("type_pp", toJson (if isCleanSurfaceText tPP then tPP else "")),
                          ("safe", toJson false)
                        ]

          -- 2. Check non-whnfFixed & ldecl local binders in TermInfo
          if ti.isBinder then
            if let .fvar fid := ti.expr then
              if let some ldecl := ti.lctx.find? fid then
                if !ldecl.userName.hasMacroScopes && !ldecl.isImplementationDetail then
                  let uName := match ti.stx.getId with
                    | .str .anonymous nm => nm
                    | _ => ldecl.userName.toString
                  if !uName.isEmpty && !uName.startsWith "_" && !uName.contains '✝' then
                    if !(← seenBinderFVars.get).contains fid then
                      let rawTy := ti.expectedType?.getD ldecl.type
                      let ty := instExpr finalMctx? ci rawTy
                      let isLetDecl := match ldecl with | .ldecl (nondep := false) .. => true | _ => false
                      if isLetDecl || !isWhnfFixedType ti.lctx stAfter.env ty then
                        seenBinderFVars.modify (·.insert fid)
                        let tyPP ← try
                          runMetaAt ci mctx ti.lctx (ppExprClean ty false false false)
                        catch _ => pure ""
                        let tacSpanJson : Json := match findEnclosingTactic tacticEntries sByte eByte with
                          | some te => toJson #[te.startByte, te.endByte]
                          | none => Json.null
                        -- Even a fixed let can appear in a later pattern's
                        -- type. Retain that edge separately from linter risks.
                        let dest := if isWhnfFixedType ti.lctx stAfter.env ty then fixedLetsRef else bindersRef
                        dest.modify fun arr => arr.push <| spanItem sByte eByte [
                          ("user_name", toJson uName),
                          ("type_head", toJson (typeHeadName ty)),
                          ("local_let_deps", toJson (localLetDeps ti.lctx ty)),
                          ("type_pp", toJson (if isCleanSurfaceText tyPP then tyPP else "")),
                          ("in_tactic_span", tacSpanJson)
                        ]

          -- 3. Check implicit applications (`mentions_local_let` instances & function params)
          if !ti.isBinder && !isUnderscore then
            if !conflicts.contains key && !(← seenAppSpans.get).contains key then
              if let some appJson ← inspectImplicitApp exactCache witnesses topScope finalMctx?
                  levelNames rawBytes tacticEntries ci ti sByte eByte then
                seenAppSpans.modify (·.insert key)
                appsRef.modify (·.push appJson)

        -- Pass 2b: Inspect all `ldecl` (`let` bindings) and non-`whnfFixed` `cdecl` binders
        -- introduced in `TacticInfo` local contexts within `[pStart, pEnd]`
        for te in tacticEntries do
          if !isContainerTacticKind te.headKind && !te.tinfo.goalsAfter.isEmpty then
            let mut beforeFVars : Std.HashSet FVarId := {}
            if let some gBefore := te.tinfo.goalsBefore.head? then
              if let some gBeforeDecl := te.tinfo.mctxBefore.findDecl? gBefore then
                for d in gBeforeDecl.lctx do
                  beforeFVars := beforeFVars.insert d.fvarId
            for gAfter in te.tinfo.goalsAfter do
              if let some gAfterDecl := te.tinfo.mctxAfter.findDecl? gAfter then
                let mctxAfter := finalMctx?.getD te.tinfo.mctxAfter
                for ldecl in gAfterDecl.lctx do
                  if !beforeFVars.contains ldecl.fvarId && !(← seenBinderFVars.get).contains ldecl.fvarId then
                    if !ldecl.userName.hasMacroScopes && !ldecl.isImplementationDetail then
                      let uName := ldecl.userName.toString
                      if !uName.isEmpty && !uName.startsWith "_" && !uName.contains '✝' then
                        let ty := instExpr finalMctx? te.ci ldecl.type
                        let isLetDecl := match ldecl with | .ldecl (nondep := false) .. => true | _ => false
                        if isLetDecl || !isWhnfFixedType gAfterDecl.lctx stAfter.env ty then
                          seenBinderFVars.modify (·.insert ldecl.fvarId)
                          let tyPP ← try
                            runMetaAt te.ci mctxAfter gAfterDecl.lctx
                              (ppExprClean ty false false false)
                          catch _ => pure ""
                          let dest := if isWhnfFixedType gAfterDecl.lctx stAfter.env ty then fixedLetsRef else bindersRef
                          dest.modify fun arr => arr.push <| spanItem te.startByte te.endByte [
                            ("user_name", toJson uName),
                            ("type_head", toJson (typeHeadName ty)),
                            ("local_let_deps", toJson (localLetDeps gAfterDecl.lctx ty)),
                            ("type_pp", toJson (if isCleanSurfaceText tyPP then tyPP else "")),
                            ("in_tactic_span", toJson #[te.startByte, te.endByte])
                          ]

        let deep := decl?.bind (·.value? true) |>.any PlBatch.needsCompression
        let mut localHB := ""
        if isBy && !deep && (wanted.contains fullName || hbUsed >= 12000 ||
            (hbMax > 0 && hbUsed * 100 >= 4 * hbMax)) then
          for te in tacticEntries do
            if te.startByte != pStart.byteIdx || te.endByte != pEnd.byteIdx then continue
            localHB ← PlBatch.smallProof te.tinfo fun m lctx proof ty => do
              let ci := { te.ci with env := fBefore.commandState.env }
              let pp ← try runMetaAt ci m lctx (ppExprClean proof) catch _ => pure ""
              if !isCleanSurfaceText pp || pp.utf8ByteSize > 256 then return ""
              if ← verifyTermAgainst topScope ci m lctx levelNames pp ty proof then return pp
              return ""
            if !localHB.isEmpty then break
        let mut holes ← holesRef.get
        let mut recordedHoles : Std.HashSet (Nat × Nat) := {}
        for item in holes do
          recordedHoles := recordedHoles.insert (item.startByte, item.endByte)
        -- Keep the location even when no closed, unambiguous assignment
        -- survived instantiation. Such a site can never license a splice.
        for entry in termEntries do
          if entry.ti.stx.getKind != ``Parser.Term.hole then continue
          let s := entry.startByte
          let e := entry.endByte
          if e != s + 1 || rawBytes[s]! != 95 || recordedHoles.contains (s, e) then continue
          recordedHoles := recordedHoles.insert (s, e)
          holes := holes.push <| spanItem s e [
            ("expr_pp", toJson ""), ("type_pp", toJson ""), ("safe", toJson false)]
        let apps ← appsRef.get
        let binders ← bindersRef.get
        declJsons := declJsons.push <| Json.mkObj [
          ("name", toJson fullName), ("needs_compression", toJson deep), ("local_hb", toJson localHB),
          ("kind", toJson kindStr),
          ("decl_span", toJson #[dStart.byteIdx, dEnd.byteIdx]),
          ("proof_span", toJson #[pStart.byteIdx, pEnd.byteIdx]),
          ("is_by_tactic", toJson isBy),
          ("hb_used", toJson hbUsed),
          ("hb_max", toJson hbMax),
          ("holes", sourceOrdered holes),
          ("implicit_apps", sourceOrdered apps),
          ("instance_dependencies", instanceDependencies (← witnesses.get)),
          ("non_whnf_fixed_binders", sourceOrdered binders),
          ("fixed_local_lets", sourceOrdered (← fixedLetsRef.get)),
          ("tactic_steps", sourceOrdered tacticsJson)
        ]
  return declJsons
end PlExtractInfo
