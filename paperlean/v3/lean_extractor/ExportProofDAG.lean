import BatchFrontendWorker

open Lean Elab Command Frontend Meta PrettyPrinter

namespace PlExportDAG

-- Each declaration owns its counters. Replay stays sequential, so the self time
-- of a call excludes exactly the self times charged by its nested calls.
private structure Timing where
  calls : Nat := 0
  selfNs : Nat := 0
  totalNs : Nat := 0

private structure Timings where
  charged : Nat := 0
  entries : Std.HashMap String Timing := {}

private abbrev Profile := Option (IO.Ref Timings)

private def measured [Monad m] [MonadLiftT BaseIO m] [MonadLiftT (ST IO.RealWorld) m] [MonadFinally m]
    (profile : Profile) (key : String) (action : Unit → m α) : m α := do
  let some ref := profile | return ← action ()
  let charged := (← ref.get).charged
  let start ← IO.monoNanosNow
  try
    action ()
  finally
    let elapsed := (← IO.monoNanosNow) - start
    ref.modify fun st =>
      let t := st.entries.getD key {}
      let own := elapsed - (st.charged - charged)
      { charged := st.charged + own
        entries := st.entries.insert key {
          calls := t.calls + 1, selfNs := t.selfNs + own, totalNs := t.totalNs + elapsed } }

private def emitProfile (profile : Profile) (decl : String) : IO Unit := do
  let some ref := profile | return
  let entries := (← ref.get).entries.toList.map fun (k, t) =>
    (k, Json.mkObj [("calls", toJson t.calls), ("self_ns", toJson t.selfNs),
                    ("total_ns", toJson t.totalNs)])
  let record := Json.mkObj [("decl", toJson decl), ("functions", Json.mkObj entries)]
  IO.eprintln ("[DAGProfile] " ++ record.compress)

private def hasSubstr (s pat : String) : Bool :=
  s.contains pat

private def stripLocalPrivatePrefix (env : Environment) (s : String) : String :=
  let pfx := s!"_private.{env.mainModule}.0."
  if s.contains pfx then s.replace pfx "" else s

private def isCleanSurfaceText (s : String) : Bool :=
  let t := s.trimAscii.toString
  !t.isEmpty &&
  !t.contains '✝' &&
  !hasSubstr t "⋯" &&
  !hasSubstr t "?m." &&
  !hasSubstr t "?_" &&
  !hasSubstr t "_private." &&
  !hasSubstr t "_fvar." &&
  !hasSubstr t "sorryAx" &&
  !hasSubstr t "sorry" &&
  !hasSubstr t "native_decide" &&
  !hasSubstr t "set_option"

private structure SizeVisitState where
  vis : Std.HashSet Expr := {}
  cnt : Nat := 0

private partial def exprDagSizeAtMost (root : Expr) (limit : Nat) : Bool :=
  let rec visit (e : Expr) : StateM SizeVisitState Bool := do
    let action ← modifyGet fun st =>
      if st.cnt > limit then
        ((2 : Nat), st)
      else if st.vis.contains e then
        ((1 : Nat), st)
      else
        ((0 : Nat), { vis := st.vis.insert e, cnt := st.cnt + 1 })
    if action == 2 then return false
    if action == 1 then return true
    match e with
    | .app f a =>
      if !(← visit f) then return false
      visit a
    | .lam _ d b _ =>
      if !(← visit d) then return false
      visit b
    | .forallE _ d b _ =>
      if !(← visit d) then return false
      visit b
    | .letE _ t v b _ =>
      if !(← visit t) then return false
      if !(← visit v) then return false
      visit b
    | .mdata _ b => visit b
    | .proj _ _ b => visit b
    | _ => return true
  (visit root).run {} |>.1

private def hasAuxMarker (nm : Name) : Bool :=
  let s := nm.toString
  hasSubstr s "._proof_" ||
  hasSubstr s ".proof_" ||
  hasSubstr s "._simp_" ||
  hasSubstr s "._auxLemma" ||
  hasSubstr s "._omega_" ||
  hasSubstr s "._grind_" ||
  hasSubstr s "._ring_" ||
  hasSubstr s "._rsimp_"

/-- True when `n` is a command-local auxiliary constant (not present in `envBefore`, e.g.,
    `_simp_*`, `_auxLemma.*`, `_proof_*` created by tactics during this command) OR a
    compiler-synthesized auxiliary proof constant that should be unfolded before pretty-printing.
    Local user `private` declarations from earlier commands in the module are preserved. -/
private def shouldInlineAuxConst (envBefore envAfter : Environment) (n : Name) : Bool :=
  if !envBefore.contains n then
    match envAfter.find? n with
    | some (.thmInfo _) => true
    | some (.defnInfo _) => true
    | _ => false
  else
    match envAfter.find? n with
    | some (.thmInfo info) =>
      if isPrivateName n then
        if mkPrivateName envAfter (privateToUserName n) == n then
          hasAuxMarker (privateToUserName n) && exprDagSizeAtMost info.value 800
        else
          exprDagSizeAtMost info.value 120
      else
        hasAuxMarker n && exprDagSizeAtMost info.value 800
    | _ => false

/-- Memoized, size-bounded unfolding of command-local and compiler-synthesized auxiliary
    proof theorems so the exported proof term only references constants in `envBefore`. -/
private partial def inlineAuxConsts (envBefore envAfter : Environment) (fuel : Nat) (e : Expr) : Expr :=
  let rec go (f : Nat) (cur : Expr) : StateM (Std.HashMap Expr Expr) Expr := do
    if f == 0 then
      return cur
    if let some cached := (← get).get? cur then
      return cached
    if (← get).size > 100000 then
      return cur
    let res ← match cur with
      | .app .. =>
        let fn := cur.getAppFn
        let args := cur.getAppArgs
        match fn with
        | .const c us =>
          if shouldInlineAuxConst envBefore envAfter c then
            match envAfter.find? c with
            | some info =>
              match info.value? (allowOpaque := true) with
              | some val =>
                let inst := val.instantiateLevelParams info.levelParams us
                let applied := inst.beta args
                go (f - 1) applied
              | none =>
                let args' ← args.mapM (go f)
                pure (mkAppN fn args')
            | none =>
              let args' ← args.mapM (go f)
              pure (mkAppN fn args')
          else
            let args' ← args.mapM (go f)
            pure (mkAppN fn args')
        | _ =>
          let fn' ← go f fn
          let args' ← args.mapM (go f)
          pure (mkAppN fn' args')
      | .const c us =>
        if shouldInlineAuxConst envBefore envAfter c then
          match envAfter.find? c with
          | some info =>
            match info.value? (allowOpaque := true) with
            | some val => go (f - 1) (val.instantiateLevelParams info.levelParams us)
            | none => pure cur
          | none => pure cur
        else
          pure cur
      | .lam n d b bi =>
        pure (.lam n (← go f d) (← go f b) bi)
      | .forallE n d b bi =>
        pure (.forallE n (← go f d) (← go f b) bi)
      | .letE n t v b nd =>
        pure (.letE n (← go f t) (← go f v) (← go f b) nd)
      | .mdata m b =>
        pure (.mdata m (← go f b))
      | .proj tn idx b =>
        pure (.proj tn idx (← go f b))
      | _ => pure cur
    modify (·.insert cur res)
    return res
  (go fuel e).run {} |>.1

private def isReservedSurfaceIdent (s : String) : Bool :=
  s == "this" || s == "by" || s == "let" || s == "have" || s == "fun" ||
  s == "in" || s == "match" || s == "with" || s == "where" || s == "do" ||
  s == "if" || s == "then" || s == "else" || s == "forall" || s == "end" ||
  s == "show" || s == "from" || s == "return" || s == "try" || s == "catch"

private def needsBinderClean (n : Name) : Bool :=
  if n.hasMacroScopes || n.isAnonymous || n.isInternalOrNum then
    true
  else
    match n with
    | .str .anonymous s =>
      s.isEmpty || s.startsWith "_" || s.contains '✝' || isReservedSurfaceIdent s
    | _ => true

private structure CleanBinderState where
  cache  : Std.HashMap Expr Expr := {}
  nextId : Nat := 0

/-- Deterministic, O(DAG), sharing-preserving alpha-renaming of macro-scoped/hygienic
    binder names in `lam`/`letE`/`forallE` nodes to clean surface identifiers `_b<id>`. -/
private partial def cleanBinderNames (root : Expr) : Expr :=
  let rec go (e : Expr) : StateM CleanBinderState Expr := do
    if let some cached := (← get).cache.get? e then
      return cached
    let freshName (n : Name) : StateM CleanBinderState Name := do
      if needsBinderClean n then
        modifyGet fun st => (Name.mkSimple s!"_b{st.nextId}", { st with nextId := st.nextId + 1 })
      else
        pure n
    let res ← match e with
      | .app f a => pure (.app (← go f) (← go a))
      | .lam n d b bi =>
        let n' ← freshName n
        pure (.lam n' (← go d) (← go b) bi)
      | .forallE n d b bi =>
        let n' ← freshName n
        pure (.forallE n' (← go d) (← go b) bi)
      | .letE n t v b nd =>
        let n' ← freshName n
        if nd then
          -- Rewrite non-dependent `have` (`nonDep := true`) into a beta-redex so nested
          -- `have ... := have ...; ...; ...` never triggers Lean's semicolon parser ambiguity.
          pure (.app (.lam n' (← go t) (← go b) .default) (← go v))
        else
          pure (.letE n' (← go t) (← go v) (← go b) false)
      | .mdata m b => pure (.mdata m (← go b))
      | .proj tn idx b => pure (.proj tn idx (← go b))
      | _ => pure e
    modify fun st => { st with cache := st.cache.insert e res }
    return res
  (go root).run {} |>.1

private def capAdd (a b : Nat) (cap : Nat := 10000000) : Nat :=
  let s := a + b
  if s > cap then cap else s

structure SubexprStats where
  counts    : Std.HashMap Expr Nat
  treeSizes : Std.HashMap Expr Nat
  postOrder : Array Expr
  dagNodes  : Nat
  totalSize : Nat

private structure StatsVisitState where
  counts    : Std.HashMap Expr Nat := {}
  treeSizes : Std.HashMap Expr Nat := {}
  postOrder : Array Expr := #[]

/-- Memoized in-place O(DAG) collection of reference counts, capped tree sizes, and bottom-up order. -/
private partial def collectSubexprStats (root : Expr) : SubexprStats :=
  let rec visit (e : Expr) : StateM StatsVisitState Nat := do
    let seen ← modifyGet fun st =>
      let cur := st.counts.getD e 0
      (cur != 0, { st with counts := st.counts.insert e (cur + 1) })
    if seen then
      return (← get).treeSizes.getD e 1
    let sz ← match e with
      | .app f a => do
        let sf ← visit f
        let sa ← visit a
        pure (capAdd 1 (capAdd sf sa))
      | .lam _ d b _ => do
        let sd ← visit d
        let sb ← visit b
        pure (capAdd 1 (capAdd sd sb))
      | .forallE _ d b _ => do
        let sd ← visit d
        let sb ← visit b
        pure (capAdd 1 (capAdd sd sb))
      | .letE _ t v b _ => do
        let st ← visit t
        let sv ← visit v
        let sb ← visit b
        pure (capAdd 1 (capAdd st (capAdd sv sb)))
      | .mdata _ b => visit b
      | .proj _ _ b => do
        let sb ← visit b
        pure (capAdd 1 sb)
      | _ => pure 1
    modify fun st =>
      let po' :=
        if !e.hasLooseBVars && !e.hasMVar then
          match e with
          | .app .. | .proj .. | .lam .. | .letE .. => st.postOrder.push e
          | _ => st.postOrder
        else st.postOrder
      { st with treeSizes := st.treeSizes.insert e sz, postOrder := po' }
    return sz
  let (totalSz, stFinal) := (visit root).run {}
  {
    counts := stFinal.counts
    treeSizes := stFinal.treeSizes
    postOrder := stFinal.postOrder
    dagNodes := stFinal.counts.size
    totalSize := totalSz
  }

/-- Memoized single-pass multi-target subexpression replacement. -/
private partial def applySubstMap (subst : Std.HashMap Expr Expr) (root : Expr) : Expr :=
  if subst.isEmpty then root
  else
    let rec go (e : Expr) : StateM (Std.HashMap Expr Expr) Expr := do
      if let some repl := subst.get? e then
        return repl
      if let some cached := (← get).get? e then
        return cached
      let res ← match e with
        | .app f a => pure (.app (← go f) (← go a))
        | .lam n d b bi => pure (.lam n (← go d) (← go b) bi)
        | .forallE n d b bi => pure (.forallE n (← go d) (← go b) bi)
        | .letE n t v b nd => pure (.letE n (← go t) (← go v) (← go b) nd)
        | .mdata m b => pure (.mdata m (← go b))
        | .proj tn idx b => pure (.proj tn idx (← go b))
        | _ => pure e
      modify (·.insert e res)
      return res
    (go root).run {} |>.1

private structure FVarVisitState where
  vis    : Std.HashSet Expr := {}
  counts : Std.HashMap FVarId Nat := {}

/-- Memoized in-place O(DAG) collection of FVarId occurrence counts inside `root`. -/
private partial def collectFVarCounts (root : Expr) : Std.HashMap FVarId Nat :=
  let rec visit (e : Expr) : StateM FVarVisitState Unit := do
    if !e.hasFVar then
      return
    match e with
    | .fvar fid =>
      modify fun st => { st with counts := st.counts.insert fid (st.counts.getD fid 0 + 1) }
    | _ =>
      let already ← modifyGet fun st =>
        if st.vis.contains e then (true, st)
        else (false, { st with vis := st.vis.insert e })
      if already then
        return
      match e with
      | .app f a => visit f; visit a
      | .lam _ d b _ => visit d; visit b
      | .forallE _ d b _ => visit d; visit b
      | .letE _ t v b _ => visit t; visit v; visit b
      | .mdata _ b => visit b
      | .proj _ _ b => visit b
      | _ => pure ()
  (visit root).run {} |>.2.counts

private def typeHeadName (e : Expr) : String :=
  match e.consumeMData.getAppFn with
  | .const n _ => n.toString
  | .forallE .. => "Forall"
  | .sort .. => "Sort"
  | .fvar .. => "FVar"
  | _ => "Other"

/-- True when `Meta.whnf` terminates immediately on `ty`
    (inductive/structure/class head, Pi/Forall, Sort, or local `cdecl` fvar). -/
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

private def startsWithImplicitPi (ty : Expr) : Bool :=
  match ty.consumeMData with
  | .forallE _ _ _ .implicit => true
  | .forallE _ _ _ .instImplicit => true
  | .forallE _ _ _ .strictImplicit => true
  | _ => false

private def usesOnlyUserLevelParams (userLevels : List Name) (e : Expr) : Bool :=
  let st := collectLevelParams {} e
  st.params.all fun p => userLevels.contains p

structure PPModeConfig where
  modeName    : String
  explicit    : Bool
  universes   : Bool
  analyze     : Bool
  useNotation : Bool
  maxNodes    : Nat
  maxDagNodes : Nat
  maxSteps    : Nat

private def ppWithConfig (profile : Profile) (e : Expr) (cfg : PPModeConfig) : MetaM String := do
  let env ← getEnv
  -- Lean runs the position-sensitive top-down analyzer *before* the delaborator
  -- enforces pp.maxSteps. Charge that optional pass against expanded size, after
  -- substitution. Large roots still use the same DAG, aliases, PP and replay.
  let analyze ← if cfg.analyze then do
    let expanded ← measured profile "analysisSize" fun _ => pure (collectSubexprStats e).totalSize
    if expanded > cfg.maxSteps then
      measured profile "compactFallback" fun _ => pure false
    else pure true
  else pure false
  withOptions (fun o =>
    let o := pp.sanitizeNames.set o true
    let o := pp.privateNames.set o false
    let o := pp.proofs.set o true
    let o := pp.deepTerms.set o true
    let o := pp.maxSteps.set o cfg.maxSteps
    let o := pp.instantiateMVars.set o true
    let o := pp.mvars.set o true
    let o := pp.funBinderTypes.set o true
    let o := pp.letVarTypes.set o true
    let o := pp.piBinderNames.hygienic.set o false
    let o := pp.explicit.set o cfg.explicit
    let o := pp.universes.set o cfg.universes
    let o := pp.analyze.set o analyze
    let o := pp.notation.set o cfg.useNotation
    let o := pp.motives.all.set o cfg.explicit
    let o := if cfg.explicit && !cfg.useNotation then
      let o := pp.coercions.set o false
      let o := pp.structureInstances.set o false
      let o := pp.fieldNotation.set o false
      let o := pp.match.set o false
      o
    else
      let o := pp.coercions.types.set o true
      o
    o) do
    let fmt ← measured profile "ppExpr" fun _ =>
      if analyze then measured profile "analyzedPP" fun _ => PrettyPrinter.ppExpr e
      else PrettyPrinter.ppExpr e
    measured profile "format" fun _ => pure (stripLocalPrivatePrefix env (fmt.pretty 100))

private def ppBindingType (profile : Profile) (ty : Expr) (cfg : PPModeConfig) : MetaM String :=
  ppWithConfig profile ty { cfg with maxSteps := min cfg.maxSteps 15000 }

private def indentMultiline (text : String) (contIndent : String) : String :=
  let parts := text.splitOn "\n"
  match parts with
  | [] => ""
  | head :: tail =>
    let indentedTail := tail.map fun ln =>
      if ln.isEmpty then "" else contIndent ++ ln
    String.intercalate "\n" (head :: indentedTail)

private def lineIndentAt (rawBytes : ByteArray) (byteIdx : Nat) : String := Id.run do
  let limit := min byteIdx rawBytes.size
  let mut lineStart := 0
  let mut i := limit
  while i > 0 do
    i := i - 1
    if rawBytes[i]! == 10 then
      lineStart := i + 1
      break
  let mut spaces := 0
  let mut j := lineStart
  while j < limit && rawBytes[j]! == 32 do
    spaces := spaces + 1
    j := j + 1
  return String.ofList (List.replicate spaces ' ')

private def isWhitespaceOnlyBefore (rawBytes : ByteArray) (byteIdx : Nat) : Bool := Id.run do
  let limit := min byteIdx rawBytes.size
  let mut i := limit
  while i > 0 do
    i := i - 1
    let b := rawBytes[i]!
    if b == 10 then
      return true
    if b != 32 && b != 9 then
      return false
  return true

private def computeStepIndent (rawBytes : ByteArray) (declStart pStart : Nat) : String :=
  let declInd := lineIndentAt rawBytes declStart
  if isWhitespaceOnlyBefore rawBytes pStart then
    let pInd := lineIndentAt rawBytes pStart
    let base := if pInd.length > declInd.length then pInd else declInd
    base ++ "  "
  else
    declInd ++ "  "

structure SharedBinding where
  nodeId         : Nat
  sourcePos      : Nat := 0
  binderName     : String
  refcount       : Nat
  exprSize       : Nat
  isProp         : Bool
  typeHead       : String
  whnfFixed      : Bool
  isContextAlias : Bool
  typePP         : String
  valPP          : String
  deps           : Array Nat
  deriving Inhabited

/-- Recover only *printed* edges. Delaboration can hide entire implicit arguments.
    Use complete identifiers, so e.g. a reference to _s10 never retains _s1. -/
private def printedRefs (text : String) : Std.HashMap String Nat := Id.run do
  let mut refs : Std.HashMap String Nat := {}
  for token in text.split (fun c : Char => !isIdRest c) do
    if token.startsWith "_s" then
      let name := token.toString
      refs := refs.insert name (refs.getD name 0 + 1)
  return refs

private def findDepsInNames (text : String) (prev : Array (Nat × String)) : Array Nat := Id.run do
  let refs := printedRefs text
  let mut out := #[]
  for (nid, bname) in prev do
    if refs.contains bname then out := out.push nid
  return out

/-- Walk backwards from the root in reverse postorder. Tables are used for lookup
    only. A binding hidden by notation cannot keep its own dependencies alive. -/
private def liveBindings (bindings : Array SharedBinding) (rootPP : String) :
    Array SharedBinding := Id.run do
  let mut refs := printedRefs rootPP
  let mut live := #[]
  for b in bindings.reverse do
    let n := refs.getD b.binderName 0
    if n == 0 then continue
    let used := printedRefs (b.typePP ++ " " ++ b.valPP)
    for dep in b.deps do
      let name := bindings[dep]!.binderName
      refs := refs.insert name (refs.getD name 0 + used.getD name 0)
    live := live.push { b with refcount := n }
  return live.reverse

private def freshBinder (lctx : LocalContext) (start : Nat) : String := Id.run do
  for i in [start:start + lctx.numIndices + 1] do
    let name := s!"_s{i}"
    if (lctx.findFromUserName? (Name.mkSimple name)).isNone then return name
  unreachable!

private def renderWholeProofBody (bindings : Array SharedBinding) (rootText : String) (stepIndent : String) : String := Id.run do
  let contIndent := stepIndent ++ "  "
  let mut lines : Array String := #[]
  for b in bindings do
    let tyInd := indentMultiline b.typePP contIndent
    let valInd := indentMultiline b.valPP contIndent
    lines := lines.push s!"{stepIndent}let {b.binderName} : ({tyInd}) := ({valInd})"
  let rootInd := indentMultiline rootText contIndent
  lines := lines.push s!"{stepIndent}exact ({rootInd})"
  return "by\n" ++ String.intercalate "\n" lines.toList

private def renderSubproofReplacement (bindings : Array SharedBinding) (rootText : String)
    (stepIndent : String) (subKind : String) : String :=
  if subKind == "by_tactic" then
    let body := renderWholeProofBody bindings rootText stepIndent
    s!"({body})"
  else
    let contIndent := stepIndent ++ "  "
    if bindings.isEmpty then
      let rootInd := indentMultiline rootText contIndent
      s!"exact ({rootInd})"
    else
      let body := renderWholeProofBody bindings rootText stepIndent
      s!"exact ({body})"

/-- Reconstruct `LocalInstances` from a `LocalContext` when an `MVarDecl` is unavailable. -/
private def mkLocalInstancesFromLCtx (lctx : LocalContext) : MetaM LocalInstances := do
  let mut insts : LocalInstances := #[]
  for ldecl in lctx do
    if !ldecl.isImplementationDetail then
      let ty ← instantiateMVars ldecl.type
      if let some cls ← Meta.isClass? ty then
        insts := insts.push { className := cls, fvar := ldecl.toExpr }
  return insts

structure PreparedDAG where
  sanitizedRoot : Expr
  stats         : SubexprStats
  inaccFVars    : Array (FVarId × LocalDecl × Nat)
  topCandidates : Array (Nat × Expr × Nat × Nat)

/-- Precompute sanitized root, O(DAG) sharing stats, inaccessible FVars, and top-K
    sharing candidates ONCE per target so trying multiple PP modes does zero duplicate work. -/
private def prepareDAG (profile : Profile) (envBefore envAfter : Environment) (lctx0 : LocalContext) (root0 : Expr) : IO PreparedDAG := do
  let root1 ← measured profile "inlineAuxConsts" fun _ => pure (inlineAuxConsts envBefore envAfter 8 root0)
  let root ← measured profile "cleanBinderNames" fun _ => pure (cleanBinderNames root1)
  let fvarCounts ← measured profile "collectFVarCounts" fun _ => pure (collectFVarCounts root)
  let latestOwner : Std.HashMap Name FVarId := Id.run do
    let mut m : Std.HashMap Name FVarId := {}
    for ldecl in lctx0 do
      if !ldecl.isImplementationDetail && !needsBinderClean ldecl.userName then
        m := m.insert ldecl.userName ldecl.fvarId
    return m
  let inaccFVars : Array (FVarId × LocalDecl × Nat) := Id.run do
    let mut out := #[]
    for ldecl in lctx0 do
      if !ldecl.isImplementationDetail then
        if let some cnt := fvarCounts.get? ldecl.fvarId then
          let isInacc :=
            needsBinderClean ldecl.userName ||
            latestOwner.get? ldecl.userName != some ldecl.fvarId
          if isInacc then
            out := out.push (ldecl.fvarId, ldecl, cnt)
    return out
  let stats ← measured profile "collectSubexprStats" fun _ => pure (collectSubexprStats root)
  -- Rank once before invoking Meta.inferType. Break all ties by postorder.
  let scored : Array (Nat × Expr × Nat × Nat) := Id.run do
    let mut arr := #[]
    for idx in [:stats.postOrder.size] do
      let sub := stats.postOrder[idx]!
      let rc := stats.counts.getD sub 0
      let sz := stats.treeSizes.getD sub 1
      if rc >= 2 && sz >= 5 then
        arr := arr.push (idx, sub, rc, sz)
    let ranked := arr.qsort fun a b =>
      let sa := (a.2.2.1 - 1) * a.2.2.2
      let sb := (b.2.2.1 - 1) * b.2.2.2
      if sa == sb then a.1 < b.1 else sa > sb
    return ranked.extract 0 200
  return { sanitizedRoot := root, stats := stats, inaccFVars := inaccFVars, topCandidates := scored }

/-- Build a shared topological DAG proof using a single-pass `substMap` and strict
    `isWhnfFixedType` enforcement on every generated `let _sK`. -/
private partial def buildSharedDAG (profile : Profile) (limit : Nat)
    (prep : PreparedDAG)
    (userLevels : List Name)
    (cfg : PPModeConfig) :
    MetaM (Option (Array SharedBinding × String)) := do
  if prep.stats.dagNodes > cfg.maxDagNodes then
    return none
  let env ← getEnv

  -- Only lift inaccessible FVars in the fallback modes.
  let aliasesToLift : Array (FVarId × LocalDecl × Nat) :=
    if cfg.explicit || cfg.analyze then prep.inaccFVars else #[]

  let rec liftAliases (idx : Nat) (aliasSubst : Std.HashMap Expr Expr) (acc : Array SharedBinding)
      (prevNames : Array (Nat × String)) :
      MetaM (Option (Array SharedBinding × String)) := do
    if h : idx < aliasesToLift.size then
      let (fid, ldecl, cnt) := aliasesToLift[idx]
      let lctx ← getLCtx
      let ty := applySubstMap aliasSubst (← instantiateMVars ldecl.type)
      if ldecl.isLet then
        let val := applySubstMap aliasSubst (← instantiateMVars ldecl.value)
        liftAliases (idx + 1) (aliasSubst.insert (.fvar fid) val) acc prevNames
      else if isWhnfFixedType lctx env ty && (!ty.isSort || usesOnlyUserLevelParams userLevels ty) then
        let tyPP ← try ppBindingType profile ty cfg catch _ => pure ""
        if isCleanSurfaceText tyPP then
          let bname := freshBinder lctx acc.size
          let nid := acc.size
          let isP ← try isProp ty catch _ => pure false
          let deps := findDepsInNames tyPP prevNames
          let aliasVal := "by assumption"
          let binding : SharedBinding := {
            nodeId := nid
            binderName := bname
            refcount := max cnt 1
            exprSize := 1
            isProp := isP
            typeHead := typeHeadName ty
            whnfFixed := true
            isContextAlias := true
            typePP := tyPP
            valPP := aliasVal
            deps := deps
          }
          withLetDecl (Name.mkSimple bname) ty (.fvar fid) fun fv =>
            liftAliases (idx + 1) (aliasSubst.insert (.fvar fid) fv)
              (acc.push binding) (prevNames.push (nid, bname))
        else if !cfg.explicit then
          liftAliases (idx + 1) aliasSubst acc prevNames
        else
          return none
      else if !cfg.explicit then
        liftAliases (idx + 1) aliasSubst acc prevNames
      else
        return none
    else
      -- Filter the pre-ranked top-K candidates with `Meta.inferType` + `isWhnfFixedType`
      let lctx ← getLCtx
      let mut selected : Array (Nat × Expr × Nat × Nat × Expr × Bool) := #[]
      if cfg.maxNodes > 0 then
        for (pos, origSub, rc, sz) in prep.topCandidates do
          if selected.size >= cfg.maxNodes then
            break
          let ok? ← try
            let ty ← instantiateMVars (← measured profile "inferType" fun _ => inferType origSub)
            if isWhnfFixedType lctx env ty && !startsWithImplicitPi ty &&
                !(ty.isForall && origSub.isApp && !cfg.explicit) then
              if ty.isSort then
                pure none
              else
                let isP ← isProp ty
                pure (some (ty, isP))
            else
              pure none
          catch _ => pure none
          if let some (ty, isP) := ok? then
            selected := selected.push (pos, origSub, rc, sz, ty, isP)
      -- Spend the node budget on the highest savings, then bind children first.
      selected := selected.qsort fun a b => a.1 < b.1

      -- Running the recursive binder again from the outer context lets us
      -- discard single-use nodes without rewriting or capturing printed text.
      let rec bindShared (keep : Std.HashSet Nat) (j : Nat) (substMap : Std.HashMap Expr Expr)
          (accB : Array SharedBinding) (pNames : Array (Nat × String)) :
          MetaM (Option (Array SharedBinding × String)) := do
        if hj : j < selected.size then
          let (pos, origSub, rc, sz, origTy, isP) := selected[j]
          if !keep.contains pos then
            return ← bindShared keep (j + 1) substMap accB pNames
          let curSub ← measured profile "applySubstMap" fun _ => pure (applySubstMap substMap origSub)
          let curTy ← measured profile "applySubstMap" fun _ => pure (applySubstMap substMap origTy)
          -- Substituting a previous let can turn a fixed head into a reducible one.
          if !isWhnfFixedType (← getLCtx) env curTy then
            return ← bindShared keep (j + 1) substMap accB pNames
          let tyPP ← try ppBindingType profile curTy cfg catch _ => pure ""
          let valPP ← try ppWithConfig profile curSub cfg catch _ => pure ""
          if isCleanSurfaceText tyPP && isCleanSurfaceText valPP &&
              valPP.utf8ByteSize > 3 && valPP.utf8ByteSize <= 32000 then
            let bname := freshBinder (← getLCtx) accB.size
            let nid := accB.size
            let deps := findDepsInNames (valPP ++ " " ++ tyPP) pNames
            let binding : SharedBinding := {
              nodeId := nid
              sourcePos := pos
              binderName := bname
              refcount := rc
              exprSize := sz
              isProp := isP
              typeHead := typeHeadName curTy
              whnfFixed := true
              isContextAlias := false
              typePP := tyPP
              valPP := valPP
              deps := deps
            }
            withLetDecl (Name.mkSimple bname) curTy curSub fun fv =>
              bindShared keep (j + 1) (substMap.insert origSub fv)
                (accB.push binding) (pNames.push (nid, bname))
          else
            bindShared keep (j + 1) substMap accB pNames
        else
          let finalRoot ← measured profile "applySubstMap" fun _ => pure (applySubstMap substMap prep.sanitizedRoot)
          let rootPP ← try ppWithConfig profile finalRoot cfg catch _ => pure ""
          if isCleanSurfaceText rootPP then
            -- A root alone already over budget cannot be made to fit by
            -- adding the live let bindings. Avoid scanning it for references.
            if rootPP.utf8ByteSize > limit then
              return some (#[], rootPP)
            return some (liveBindings accB rootPP, rootPP)
          else
            return none

      let mut keep := selected.foldl (fun ids t => ids.insert t.1) ({} : Std.HashSet Nat)
      for _ in [:3] do
        let some (live, rootPP) ← bindShared keep 0 aliasSubst acc prevNames | return none
        if live.all (fun b => b.isContextAlias || b.refcount >= 2) then
          return some (live, rootPP)
        keep := {}
        for b in live do
          if !b.isContextAlias && b.refcount >= 2 then keep := keep.insert b.sourcePos
      return none

  liftAliases 0 {} #[] #[]

private def parseTermInScope (env : Environment) (opts : Options)
    (currNamespace : Name) (openDecls : List OpenDecl)
    (input : String) : Except String Syntax :=
  let p := Parser.andthenFn Parser.whitespace (Parser.categoryParserFnImpl `term)
  let ictx := Parser.mkInputContext input "<dag-term-replay>"
  let pmctx : Parser.ParserModuleContext := {
    env := env
    options := opts
    currNamespace := currNamespace
    openDecls := openDecls
  }
  let s := p.run ictx pmctx (Parser.getTokenTable env) (Parser.mkParserState input)
  if !s.allErrors.isEmpty then
    Except.error (s.toErrorMsg ictx)
  else if ictx.atEnd s.pos then
    Except.ok s.stxStack.back
  else
    Except.error ((s.mkError "end of input").toErrorMsg ictx)

/-- Execute a `CoreM` action using `info`'s exact options, namespace, openDecls, and
    declared heartbeat budget (unlike `ContextInfo.runCoreM`, which initializes `Core.Context`
    with empty options before applying `withOptions`). -/
private def runCoreMWithScope (info : ContextInfo) (env : Environment) (x : CoreM α) : IO α := do
  let env' := env.setExporting false
  (·.1) <$>
    x.toIO
      { currNamespace := info.currNamespace
        openDecls := info.openDecls
        options := info.options
        fileName := "<InfoTree>"
        fileMap := default }
      { env := env', ngen := info.ngen }

/-- Recheck the elaborated annotations, including any notation and coercions
    introduced by parsing. Open each preceding let in its actual local context. -/
private def checkSharedTypes (term : Expr) (bindings : List SharedBinding) : MetaM Bool := do
  match bindings with
  | [] => return true
  | b :: rest =>
    let .letE name ty val body _ := term.consumeMData | return false
    if name.eraseMacroScopes != Name.mkSimple b.binderName ||
        !isWhnfFixedType (← getLCtx) (← getEnv) ty then return false
    withLetDecl name ty val fun fv => checkSharedTypes (body.instantiate1 fv) rest

/-- Tier-1 fast term-level replay: parse (with full `currNamespace`, `openDecls`, and `options`
    so `open scoped` notations work) and elaborate `candText` via `Term.elabTermEnsuringType`
    at the exact `LocalContext`, `LocalInstances`, `MetavarContext`, and `userLevelNames`. -/
private def verifyTermReplay (profile : Profile)
    (envBefore : Environment)
    (ci : ContextInfo)
    (mctx : MetavarContext)
    (lctx : LocalContext)
    (localInsts : LocalInstances)
    (expectedType : Expr)
    (userLevels : List Name)
    (candText : String) (bindings : Array SharedBinding) : IO (Except String Unit) := do
  match parseTermInScope envBefore ci.options ci.currNamespace ci.openDecls candText with
  | .error parseErr => return .error s!"parse: {parseErr}"
  | .ok stx =>
    try
      let res ← runCoreMWithScope ci envBefore do
        Core.resetMessageLog
        let termAction : TermElabM (Except String Unit) := do
          let e ← measured profile "elabTermEnsuringType" fun _ => Term.elabTermEnsuringType stx (some expectedType)
          Term.synthesizeSyntheticMVarsNoPostponing
          let e ← instantiateMVars e
          let log ← Core.getMessageLog
          if log.hasErrors then
            let mut firstErr := "elab_error"
            for m in log.toList do
              if m.severity == .error then
                firstErr ← m.toString
                break
            return .error s!"elab: {firstErr}"
          if e.hasMVar then
            return .error "has_mvar"
          if e.hasSorry then
            return .error "has_sorry"
          if !(← checkSharedTypes e bindings.toList) then
            return .error "unstable_binding_type"
          measured profile "Meta.check" fun _ => Meta.check e
          let eTy ← Meta.inferType e
          if !(← measured profile "isDefEq" fun _ => Meta.isDefEq eTy expectedType) then
            return .error "type_mismatch"
          return .ok ()
        let metaAction : MetaM (Except String Unit) :=
          Term.TermElabM.run' termAction
            { errToSorry := false, declName? := ci.parentDecl? }
            { levelNames := userLevels }
        (·.1) <$> metaAction.run { lctx := lctx, localInstances := localInsts } { mctx := mctx }
      return res
    catch ex =>
      return .error s!"ex: {ex.toString}"

/-- Tier-2 exact command-level replay: splice `edits` into the original command source
    and run `Parser.parseCommand` + `Command.elabCommandTopLevel` from `fBefore.commandState`,
    checking the elaborated declaration and returning diagnostic heartbeats. -/
private def verifyCommandReplay (profile : Profile)
    (fBefore : Frontend.State)
    (rawBytes : ByteArray)
    (cmdStart cmdEnd : Nat)
    (edits : Array (Nat × Nat × String))
    (declConstName : Name) : IO (Except String Nat) := do
  try
    let sortedEdits := edits.qsort fun a b => a.1 < b.1
    let mut outStr := lineIndentAt rawBytes cmdStart
    let mut cursor := cmdStart
    for (s, e, repl) in sortedEdits do
      if s < cursor || e > cmdEnd || s > e then
        return .error "bad_span"
      let seg := String.fromUTF8! (rawBytes.extract cursor s)
      outStr := outStr ++ seg ++ repl
      cursor := e
    let tailSeg := String.fromUTF8! (rawBytes.extract cursor cmdEnd)
    outStr := outStr ++ tailSeg ++ "\n"

    let replayState0 : Command.State := {
      fBefore.commandState with
      messages := {}
      infoState := { enabled := true }
    }
    let scope := replayState0.scopes.head!
    let inputCtx := Parser.mkInputContext outStr "<dag-cmd-replay>"
    let pmctx : Parser.ParserModuleContext := {
      env := replayState0.env
      options := scope.opts
      currNamespace := scope.currNamespace
      openDecls := scope.openDecls
    }
    let (stx, ps1, parseMsgs) := Parser.parseCommand inputCtx pmctx {} {}
    if parseMsgs.hasErrors || Parser.isTerminalCommand stx then
      let mut msgStr := "parse_cmd_err"
      for m in parseMsgs.toList do
        if m.severity == .error then
          msgStr ← m.toString
          break
      return .error s!"parse1: {msgStr}"
    let (nextStx, _, nextMsgs) := Parser.parseCommand inputCtx pmctx ps1 {}
    if nextMsgs.hasErrors || !Parser.isTerminalCommand nextStx then
      let mut msgStr := "trailing_tokens"
      for m in nextMsgs.toList do
        if m.severity == .error then
          msgStr ← m.toString
          break
      return .error s!"parse2: {msgStr}"

    let cmdCtx : Command.Context := {
      cmdPos := 0
      fileName := "<dag-cmd-replay>"
      fileMap := inputCtx.fileMap
      snap? := none
      cancelTk? := none
    }
    let hb0 ← IO.getNumHeartbeats
    let elabRes ← measured profile "Command.elabCommandTopLevel" fun _ =>
      EIO.toIO' <| ((Command.elabCommandTopLevel stx) cmdCtx).run { replayState0 with messages := parseMsgs }
    let hb1 ← IO.getNumHeartbeats
    match elabRes with
    | .error ex =>
      return .error s!"elab_ex: {← ex.toMessageData.toString}"
    | .ok (_, replay) =>
      let stReplay := PlBatch.collectDiagnostics replay
      if stReplay.messages.hasErrors then
        let mut msgStr := "cmd_elab_err"
        for m in stReplay.messages.toList do
          if m.severity == .error then
            msgStr ← m.toString
            break
        return .error s!"cmd_err: {msgStr}"
      let cinfo? :=
        match stReplay.env.find? declConstName with
        | some ci => some ci
        | none => stReplay.env.find? (mkPrivateName stReplay.env declConstName)
      match cinfo? with
      | none => return .error s!"missing_const: {declConstName}"
      | some cinfo =>
        match cinfo.value? (allowOpaque := true) with
        | none => return .error "no_value"
        | some val =>
          if val.hasSorry then
            return .error "has_sorry"
          return .ok ((hb1 - hb0) / 1000)
  catch ex =>
    return .error s!"catch: {ex.toString}"

private def isLemmaKind (n : Name) : Bool :=
  match n with
  | .str _ s => s == "lemma"
  | _ => false

private partial def hasPrivateModifier (stx : Syntax) : Bool :=
  if stx.getKind == ``Parser.Command.private then true
  else if stx.isAtom && stx.getAtomVal == "private" then true
  else stx.getArgs.any hasPrivateModifier

private partial def searchDeclValSimple (s : Syntax) : Option Syntax :=
  if s.getKind == ``Parser.Command.declValSimple && s.getNumArgs >= 2 then
    some s[1]
  else
    s.getArgs.findSome? searchDeclValSimple

structure FoundDecl where
  kindStr   : String
  declStx   : Syntax
  proofStx  : Syntax
  isPrivate : Bool

/-- Recursively descend through command wrappers (`in`, etc.) to locate a `theorem` or `lemma`
    declaration and its exact `declValSimple` proof body syntax. -/
private partial def findProofDeclInCmd (stx : Syntax) : Option FoundDecl :=
  if stx.getKind == ``Parser.Command.in then
    if stx.getNumArgs >= 3 then
      findProofDeclInCmd stx[2]
    else
      stx.getArgs.findSome? findProofDeclInCmd
  else if stx.getKind == ``Parser.Command.declaration && stx.getNumArgs >= 2 then
    if stx[1].getKind == ``Parser.Command.theorem then
      match searchDeclValSimple stx[1] with
      | some pStx =>
        some {
          kindStr := "theorem"
          declStx := stx
          proofStx := pStx
          isPrivate := hasPrivateModifier stx[0]
        }
      | none => none
    else
      none
  else if isLemmaKind stx.getKind && stx.getNumArgs >= 2 then
    match searchDeclValSimple stx[1] with
    | some pStx =>
      some {
        kindStr := "lemma"
        declStx := stx
        proofStx := pStx
        isPrivate := hasPrivateModifier stx[0]
      }
    | none => none
  else
    none

private partial def findDeclIdSyntax (stx : Syntax) : Option Syntax :=
  if stx.getKind == ``Parser.Command.declId && stx.getNumArgs >= 1 then
    some stx
  else
    stx.getArgs.findSome? findDeclIdSyntax

private def extractDeclIdInfo (declStx : Syntax) : Option (Name × List Name) :=
  match findDeclIdSyntax declStx with
  | none => none
  | some declId =>
    let (shortName, optUnivDeclStx) := expandDeclIdCore declId
    let extraLevels : List Name :=
      if optUnivDeclStx.isNone then []
      else (optUnivDeclStx[1].getArgs.getEvenElems.map (·.getId)).toList
    some (shortName, extraLevels)

structure ProofTarget where
  sourceKind   : String
  ci           : ContextInfo
  mctx         : MetavarContext
  lctx         : LocalContext
  localInsts?  : Option LocalInstances
  rawProof     : Expr
  expectedType : Expr

structure VerifiedWholeResult where
  bindings        : Array SharedBinding
  rootPP          : String
  renderedProof   : String
  totalSize       : Nat
  dagNodes        : Nat
  sharedNodeCount : Nat
  replayHbUsed    : Nat
  ppMode          : String
  extractionSrc   : String

structure VerifiedSubproof where
  spanStart       : Nat
  spanEnd         : Nat
  subKind         : String
  rootPP          : String
  renderedRepl    : String
  bindings        : Array SharedBinding
  sharedNodeCount : Nat
  totalSize       : Nat
  dagNodes        : Nat
  ppMode          : String
  deriving Inhabited

private def candidateModes (allowUniv inner : Bool) : Array PPModeConfig := Id.run do
  let compact : PPModeConfig := {
    modeName := if inner then "clean_sub_dag" else "clean_dag"
    explicit := false
    universes := false
    analyze := false
    useNotation := true
    maxNodes := if inner then 24 else 80
    maxDagNodes := if inner then 6000 else 25000
    maxSteps := if inner then 30000 else 60000
  }
  let plain := { compact with
    modeName := if inner then "clean_sub_nodag" else "clean_nodag",
    maxNodes := 0, maxDagNodes := if inner then 4000 else 6000, maxSteps := 35000 }
  let analyzed := { compact with
    modeName := "analyze_dag", analyze := true,
    maxNodes := if inner then 16 else 48, maxDagNodes := 3500, maxSteps := 45000 }
  let full := { compact with
    modeName := "explicit_dag_notation", explicit := true,
    maxNodes := if inner then 16 else 40, maxDagNodes := 2500, maxSteps := 35000 }
  let bare := { full with modeName := "explicit_dag", useNotation := false, maxDagNodes := 1500 }
  let modes := #[compact, plain, analyzed, { analyzed with modeName := "analyze_nodag", maxNodes := 0 },
    full, bare]
  if allowUniv then
    return modes.push { bare with modeName := "explicit_univ_dag", universes := true }
  return modes

/-- A term and the exact text that will be spliced in the command. -/
private structure ReplayCandidate where
  bindings : Array SharedBinding
  rootPP   : String
  text     : String
  mode     : String

private def firstVerifiedTerm (profile : Profile) (envBefore : Environment) (target : ProofTarget)
    (prep : PreparedDAG) (userLevels : List Name) (localInsts : LocalInstances)
    (stepIndent : String) (limit : Nat) (subKind : String := "") :
    IO (Option ReplayCandidate) := do
  let modes := candidateModes (usesOnlyUserLevelParams userLevels prep.sanitizedRoot) (!subKind.isEmpty)
  let mut oversized := false
  let mut seen : Std.HashSet String := {}
  for cfg in modes do
    -- A too-large surface term is grounds for trying inner steps. Expanding
    -- implicit arguments cannot rescue it. Still try the other compact layout.
    if oversized && (cfg.explicit || cfg.analyze) then break
    if prep.stats.dagNodes > cfg.maxDagNodes then continue
    -- With no eligible sharing candidates, analyze_nodag is exactly the
    -- same attempt as analyze_dag (same aliases, options and PP fuel).
    if cfg.analyze && cfg.maxNodes == 0 && prep.topCandidates.isEmpty then continue
    let built? ← try
      runCoreMWithScope target.ci envBefore do
        let m := measured profile "buildSharedDAG" fun _ => buildSharedDAG profile limit prep userLevels cfg
        (·.1) <$> m.run { lctx := target.lctx, localInstances := localInsts } { mctx := target.mctx }
    catch _ => pure none
    let some (bindings, rootPP) := built? | continue
    if rootPP.utf8ByteSize > limit then
      oversized := true
      continue
    let term := renderWholeProofBody bindings rootPP stepIndent
    let text := if subKind.isEmpty then term else
      renderSubproofReplacement bindings rootPP stepIndent subKind
    if text.utf8ByteSize > limit then
      oversized := true
      continue
    if seen.contains text then continue
    seen := seen.insert text
    if let .ok () ← measured profile "verifyTermReplay" fun _ => verifyTermReplay profile envBefore target.ci target.mctx target.lctx localInsts
        target.expectedType userLevels term bindings then
      return some { bindings, rootPP, text, mode := cfg.modeName }
  return none

private def sharedCount (bindings : Array SharedBinding) : Nat :=
  bindings.foldl (fun n b => if b.isContextAlias then n else n + 1) 0

/-- Try candidate DAG rendering modes on `target`, requiring BOTH Tier-1 `elabTermEnsuringType`
    and Tier-2 `verifyCommandReplay` to succeed. -/
private def tryVerifyWholeTarget (profile : Profile)
    (fBefore : Frontend.State)
    (envAfter : Environment)
    (rawBytes : ByteArray)
    (cmdStart cmdEnd pStart pEnd : Nat)
    (stepIndent : String)
    (declConstName : Name)
    (userLevels : List Name)
    (target : ProofTarget) : IO (Option VerifiedWholeResult) := do
  if target.rawProof.hasMVar || target.rawProof.hasLooseBVars || target.rawProof.hasSorry then
    return none
  let envBefore := fBefore.commandState.env
  let prep ← measured profile "prepareDAG" fun _ => prepareDAG profile envBefore envAfter target.lctx target.rawProof
  let ciRun := { target.ci with env := envBefore, mctx := target.mctx }
  let localInsts ← match target.localInsts? with
    | some li => pure li
    | none =>
      try
        ciRun.runMetaM target.lctx (mkLocalInstancesFromLCtx target.lctx)
      catch _ => pure #[]
  let proofBytes := pEnd - pStart
  let declBytes := cmdEnd - cmdStart
  let limit := min 262144 (min (max 4096 (7 * proofBytes / 2)) (proofBytes + 2 * max 64 declBytes))
  let some cand ← measured profile "firstVerifiedTerm" fun _ => firstVerifiedTerm profile envBefore target prep userLevels localInsts stepIndent limit
    | return none
  let .ok replayHb ← measured profile "verifyCommandReplay" fun _ => verifyCommandReplay profile fBefore rawBytes cmdStart cmdEnd
      #[(pStart, pEnd, cand.text)] declConstName | return none
  return some {
    bindings := cand.bindings
    rootPP := cand.rootPP
    renderedProof := cand.text
    totalSize := prep.stats.totalSize
    dagNodes := prep.stats.dagNodes
    sharedNodeCount := sharedCount cand.bindings
    replayHbUsed := replayHb
    ppMode := cand.mode
    extractionSrc := target.sourceKind
  }

private def tacticTarget? (ci : ContextInfo) (tinfo : TacticInfo) : Option ProofTarget := do
  let g :: tail := tinfo.goalsBefore | none
  -- The first goal must be solved, and all remaining goals left alone.
  guard (tinfo.goalsAfter == tail)
  let decl ← (tinfo.mctxBefore.findDecl? g).orElse fun _ => tinfo.mctxAfter.findDecl? g
  let p := (instantiateMVarsCore tinfo.mctxAfter (.mvar g)).1
  let ty := (instantiateMVarsCore tinfo.mctxAfter decl.type).1
  let proof := if p.hasMVar then (instantiateMVarsCore ci.mctx p).1 else p
  let expected := if ty.hasMVar then (instantiateMVarsCore ci.mctx ty).1 else ty
  guard (!proof.hasMVar && !proof.hasLooseBVars && !proof.hasSorry && !expected.hasMVar)
  return {
    sourceKind := "tactic_info"
    ci := ci
    mctx := if p.hasMVar || ty.hasMVar then ci.mctx else tinfo.mctxAfter
    lctx := decl.lctx
    localInsts? := some decl.localInstances
    rawProof := proof
    expectedType := expected
  }

private structure InnerStep where
  start    : Nat
  stop     : Nat
  kind     : String
  priority : Nat
  target   : ProofTarget

/-- Keep an initial explicit goal when replacing the rest of a nested proof.
    Dropping it forces command replay to infer the target from the surrounding
    dependent term. The isolated goal can be far cheaper than that inference.
    Match the source atom because libraries can wrap the builtin tactic. -/
private def afterShow? (stx : Syntax) (s e : Nat) : Option Nat := do
  guard (stx.getKind == ``Parser.Term.byTactic)
  let seq := stx[1][0]
  guard (seq.getKind == ``Parser.Tactic.tacticSeq1Indented)
  let items := seq[0]
  guard (items.getNumArgs >= 3 && items[0][0].isAtom && items[0][0].getAtomVal == "show")
  let .original .. := items[2].getHeadInfo | none
  let pos ← items[2].getPos?
  guard (s < pos.byteIdx && pos.byteIdx < e)
  return pos.byteIdx

/-- Rank source tactics, never generated macro expansions. Short closing tactics
    can have many wrapper Info nodes sharing exactly the same byte range. -/
private def innerStep? (raw : ByteArray) (s e : Nat) (ci : ContextInfo)
    (tinfo : TacticInfo) : Option InnerStep := do
  let .original .. := tinfo.stx.getHeadInfo | none
  let k := tinfo.stx.getKind
  guard (k != nullKind && !hasSubstr k.toString "tacticSeq")
  let isBy := k == ``Parser.Term.byTactic
  let text := String.fromUTF8! (raw.extract s e)
  let head := (text.takeWhile isIdRest).toString
  let costly := ["ring_nf", "ring", "linarith", "nlinarith", "simp_rw", "simpa",
    "positivity", "norm_num", "omega", "aesop", "grind", "simp", "simp_all"].contains head
  guard (isBy || costly)
  let target ← tacticTarget? ci tinfo
  -- Allow substantial nested by-proofs as well as individual solver steps.
  guard (!isBy || !exprDagSizeAtMost target.rawProof 24)
  let tail? := afterShow? tinfo.stx s e
  -- replaceTargetDefEq can assign the old goal to @id _ ?newGoal.
  -- The retained show already constructs that transport. Re-emitting it in
  -- the tail as well adds one more id on every subsequent export.
  let p := target.rawProof.consumeMData
  let target := if tail?.isSome && p.isAppOfArity ``id 2 then
      { target with rawProof := p.appArg! }
    else target
  return {
    start := tail?.getD s
    stop := e
    kind := if isBy && tail?.isNone then "by_tactic" else "closing_tactic"
    priority := if isBy then 2 else if head == "simp" then 1 else 0
    target := target
  }

private def verifyInnerSteps (profile : Profile) (fBefore : Frontend.State) (envAfter : Environment)
    (raw : ByteArray) (cmdStart cmdEnd : Nat) (decl : Name) (userLevels : List Name)
    (steps : Array InnerStep) : IO (Array VerifiedSubproof × Nat) := do
  let prioritized := steps.qsort fun a b =>
    if a.priority != b.priority then a.priority < b.priority
    else if a.start != b.start then a.start < b.start
    else a.stop > b.stop
  let env := fBefore.commandState.env
  let mut remaining := (cmdEnd - cmdStart - 1) / 2
  let mut chosen : Array VerifiedSubproof := #[]
  let mut attempts := 0
  for step in prioritized do
    if attempts >= 16 then break
    let s := step.start
    let e := step.stop
    if chosen.any (fun other => s < other.spanEnd && other.spanStart < e) then continue
    attempts := attempts + 1
    let target := step.target
    let prep ← measured profile "prepareDAG" fun _ => prepareDAG profile env envAfter target.lctx target.rawProof
    let indent := lineIndentAt raw s ++ "  "
    let limit := min (e - s + remaining) (min 65536 (max 4096 (7 * (e - s) / 2)))
    let some cand ← measured profile "firstVerifiedTerm" fun _ => firstVerifiedTerm profile env target prep userLevels
        (target.localInsts?.getD #[]) indent limit step.kind | continue
    let original := String.fromUTF8! (raw.extract s e)
    if cand.text == original || (step.kind == "by_tactic" && cand.text == "(" ++ original ++ ")") then
      continue
    remaining := remaining - (cand.text.utf8ByteSize - (e - s))
    chosen := chosen.push {
      spanStart := s
      spanEnd := e
      subKind := step.kind
      rootPP := cand.rootPP
      renderedRepl := cand.text
      bindings := cand.bindings
      sharedNodeCount := sharedCount cand.bindings
      totalSize := prep.stats.totalSize
      dagNodes := prep.stats.dagNodes
      ppMode := cand.mode
    }
  if chosen.isEmpty then return (#[], 0)
  let replay := fun (subs : Array VerifiedSubproof) =>
    measured profile "verifyCommandReplay" fun _ => verifyCommandReplay profile fBefore raw cmdStart cmdEnd
      (subs.map fun sub => (sub.spanStart, sub.spanEnd, sub.renderedRepl)) decl
  let ordered := chosen.qsort fun a b => a.spanStart < b.spanStart
  if let .ok hb ← replay ordered then return (ordered, hb)
  if ordered.size == 1 then return (#[], 0)
  -- A failed combined replay never licenses independent, untested splices.
  let mut kept := #[]
  let mut hb := 0
  for sub in ordered do
    let trial := kept.push sub
    if let .ok n ← replay trial then
      kept := trial
      hb := n
  return (kept, hb)

private def bindingsToJson (bindings : Array SharedBinding) : Array Json :=
  bindings.map fun b =>
    Json.mkObj [
      ("id", toJson b.nodeId),
      ("binder_name", toJson b.binderName),
      ("refcount", toJson b.refcount),
      ("expr_size", toJson b.exprSize),
      ("is_prop", toJson b.isProp),
      ("type_head", toJson b.typeHead),
      ("whnf_fixed_type", toJson b.whnfFixed),
      ("is_context_alias", toJson b.isContextAlias),
      ("type_pp", toJson b.typePP),
      ("expr_pp", toJson b.valPP),
      ("deps", toJson b.deps)
    ]

def visitFrame (trace : Bool) (rawBytes : ByteArray) (frame : PlBatch.Frame) (wanted : Array String) :
    IO (Array Json) := do
  let fBefore := frame.before
  let fAfter := frame.after
  let stAfter := fAfter.commandState
  let hb0 := frame.hb0
  let hb1 := frame.hb1
  let onlyDecls := if wanted.isEmpty then none else some (Std.HashSet.ofList wanted.toList)
  let tCmd0 := frame.started
  let tElab1 := frame.elaborated
  let mut declJsons : Array Json := #[]
  if fAfter.commands.size > fBefore.commands.size then
    let cmd := fAfter.commands.back!
    if let some found := findProofDeclInCmd cmd then
      if let (some cmdStart, some cmdEnd, some pStart, some pEnd) :=
          (cmd.getPos?, cmd.getTailPos?, found.proofStx.getPos?, found.proofStx.getTailPos?) then
        let dStart := cmdStart
        let dEnd := cmdEnd
        let currNs := stAfter.scopes.head!.currNamespace
        let scopeLevels := stAfter.scopes.head!.levelNames
        let (shortNameObj, extraLevels) :=
          match extractDeclIdInfo found.declStx with
          | some p => p
          | none => (Name.mkSimple s!"decl_{pStart.byteIdx}", [])
        let shortName := shortNameObj.toString
        let declConstName := if currNs.isAnonymous then shortNameObj else currNs ++ shortNameObj
        let fullName := declConstName.toString
        if let some selected := onlyDecls then
          if !selected.contains fullName then return #[]
        let profile : Profile ← if trace then some <$> IO.mkRef { : Timings } else pure none
        let userLevels := extraLevels ++ scopeLevels
        let hbUsed := (hb1 - hb0) / 1000
        let stepIndent := computeStepIndent rawBytes cmdStart.byteIdx pStart.byteIdx

        let tInfo ← IO.monoNanosNow
        let infoSubst := stAfter.infoState.substituteLazy.get
        let cmdTrees := infoSubst.trees.toArray

        -- Collect outer TacticInfo (for `by ...`), outer TermInfo (for term proofs),
        -- first inner Info context (for env fallback), and inner closed TacticInfo spans.
        let outerTacRef ← IO.mkRef (none : Option (Nat × Nat × ContextInfo × TacticInfo))
        let outerTermRef ← IO.mkRef (none : Option (Nat × ContextInfo × TermInfo))
        let firstInnerCtxRef ← IO.mkRef (none : Option (ContextInfo × LocalContext × MetavarContext))
        let innerTacsRef ← IO.mkRef (#[] : Array InnerStep)
        let seenSteps ← IO.mkRef ({} : Std.HashSet (Nat × Nat))

        for (tree : InfoTree) in cmdTrees do
          tree.visitM' (postNode := fun ci info _ => do
            match info with
            | .ofTacticInfo tinfo =>
              if let (some s, some e) := (tinfo.stx.getPos?, tinfo.stx.getTailPos?) then
                if s.byteIdx >= pStart.byteIdx && e.byteIdx <= pEnd.byteIdx && s.byteIdx < e.byteIdx then
                  if (← firstInnerCtxRef.get).isNone then
                    if let g :: _ := tinfo.goalsBefore then
                      if let some mdecl := tinfo.mctxBefore.findDecl? g then
                        firstInnerCtxRef.set (some (ci, mdecl.lctx, tinfo.mctxAfter))
                  -- Mechanism (a): outer `by ...` TacticInfo covering `[pStart, pEnd]`
                  let isOuterSpan :=
                    (s.byteIdx == pStart.byteIdx && e.byteIdx <= pEnd.byteIdx && pEnd.byteIdx - e.byteIdx <= 8) ||
                    (s.byteIdx >= pStart.byteIdx && s.byteIdx <= pStart.byteIdx + 12 &&
                     e.byteIdx <= pEnd.byteIdx && pEnd.byteIdx - e.byteIdx <= 8)
                  if isOuterSpan && tinfo.goalsBefore.length == 1 && tinfo.goalsAfter.isEmpty then
                    let spanLen := e.byteIdx - s.byteIdx
                    let exactStart := if s.byteIdx == pStart.byteIdx then 1 else 0
                    let curBest ← outerTacRef.get
                    match curBest with
                    | none => outerTacRef.set (some (exactStart, spanLen, ci, tinfo))
                    | some (bestExact, bestLen, _, _) =>
                      if exactStart > bestExact || (exactStart == bestExact && spanLen >= bestLen) then
                        outerTacRef.set (some (exactStart, spanLen, ci, tinfo))
                  -- Independently collect closed inner steps, including short
                  -- ones near the proof start. Filter wrappers before deduplication.
                  if s.byteIdx > pStart.byteIdx then
                    let key := (s.byteIdx, e.byteIdx)
                    if !(← seenSteps.get).contains key then
                      if let some step := innerStep? rawBytes s.byteIdx e.byteIdx ci tinfo then
                        seenSteps.modify (·.insert key)
                        innerTacsRef.modify (·.push step)
            | .ofTermInfo ti =>
              if let (some s, some e) := (ti.stx.getPos?, ti.stx.getTailPos?) then
                if s.byteIdx >= pStart.byteIdx && e.byteIdx <= pEnd.byteIdx && s.byteIdx < e.byteIdx then
                  if (← firstInnerCtxRef.get).isNone then
                    firstInnerCtxRef.set (some (ci, ti.lctx, ci.mctx))
                if s.byteIdx == pStart.byteIdx && e.byteIdx <= pEnd.byteIdx &&
                    pEnd.byteIdx - e.byteIdx <= 8 then
                  let spanLen := e.byteIdx - s.byteIdx
                  let curBest ← outerTermRef.get
                  match curBest with
                  | none => outerTermRef.set (some (spanLen, ci, ti))
                  | some (bestLen, _, _) =>
                    if spanLen >= bestLen then
                      outerTermRef.set (some (spanLen, ci, ti))
            | _ => pure ()
          )

        if let some ref := profile then
          let ns := (← IO.monoNanosNow) - tInfo
          ref.modify fun st => { st with entries := st.entries.insert "infoTrees" ⟨1, ns, ns⟩ }
        -- Assemble layered outer proof targets: (a) TacticInfo, (b) TermInfo, (c) Env fallback
        let mut wholeTargets : Array ProofTarget := #[]

        if let some (_, _, ci, tinfo) := ← outerTacRef.get then
          if let some target := tacticTarget? ci tinfo then
            wholeTargets := wholeTargets.push target

        if let some (_, ci, ti) := ← outerTermRef.get then
          let p0 := (instantiateMVarsCore ci.mctx ti.expr).1
          let expTy? ← match ti.expectedType? with
            | some et => pure (some (instantiateMVarsCore ci.mctx et).1)
            | none =>
              try
                let inferred ← ti.runMetaM ci (Meta.inferType p0 >>= instantiateMVars)
                pure (some inferred)
              catch _ => pure none
          if let some expTy := expTy? then
            if !wholeTargets.any (fun t => t.rawProof == p0 && t.expectedType == expTy) then
              wholeTargets := wholeTargets.push {
                sourceKind := "term_info"
                ci := ci
                mctx := ci.mctx
                lctx := ti.lctx
                localInsts? := none
                rawProof := p0
                expectedType := expTy
              }

        -- Mechanism (b') Environment fallback (`stAfter.env.find? declConstName` / `mkPrivateName`)
        if wholeTargets.isEmpty then
          let cinfo? :=
            match stAfter.env.find? declConstName with
            | some ci => some ci
            | none => stAfter.env.find? (mkPrivateName stAfter.env declConstName)
          if let some cinfo := cinfo? then
            if let some val := cinfo.value? (allowOpaque := true) then
              if let some (ciInner, lctxInner, mctxInner) := ← firstInnerCtxRef.get then
                let mut fvars : Array Expr := #[]
                for ldecl in lctxInner do
                  if !ldecl.isImplementationDetail && !ldecl.isLet then
                    fvars := fvars.push ldecl.toExpr
                let mut curVal := val
                let mut curTy := cinfo.type
                let mut peeled := 0
                while peeled < fvars.size do
                  match curVal, curTy with
                  | .lam _ _ vb _, .forallE _ _ tb _ =>
                    let fv := fvars[peeled]!
                    curVal := vb.instantiate1 fv
                    curTy := tb.instantiate1 fv
                    peeled := peeled + 1
                  | _, _ => break
                if peeled == fvars.size then
                  wholeTargets := wholeTargets.push {
                    sourceKind := "env_const"
                    ci := ciInner
                    mctx := mctxInner
                    lctx := lctxInner
                    localInsts? := none
                    rawProof := curVal
                    expectedType := curTy
                  }

        let mut verifiedWhole : Option VerifiedWholeResult := none
        let mut errStr := if wholeTargets.isEmpty then "no_outer_proof_target" else "replay_verification_failed"

        for target in wholeTargets do
          if verifiedWhole.isNone then
            if let some res ← measured profile "tryVerifyWholeTarget" fun _ => tryVerifyWholeTarget profile fBefore stAfter.env rawBytes cmdStart.byteIdx cmdEnd.byteIdx
                pStart.byteIdx pEnd.byteIdx stepIndent declConstName userLevels target then
              verifiedWhole := some res
              errStr := ""

        let (verifiedSubs, subReplayHb) ←
          if verifiedWhole.isSome then pure (#[], 0)
          else
            measured profile "verifyInnerSteps" fun _ => do
              verifyInnerSteps profile fBefore stAfter.env rawBytes cmdStart.byteIdx cmdEnd.byteIdx
                declConstName userLevels (← innerTacsRef.get)
        if !verifiedSubs.isEmpty then errStr := ""

        let wholeAvail := verifiedWhole.isSome
        let replayVerified := wholeAvail || !verifiedSubs.isEmpty
        let (replayHbUsed, rootPP, renderedProof, nodesJson, sharedCount, totalExprSz,
             dagNodeCount, ppModeStr, extSrcStr) :=
          match verifiedWhole with
          | some vw =>
            (vw.replayHbUsed, vw.rootPP, vw.renderedProof, bindingsToJson vw.bindings,
             vw.sharedNodeCount, vw.totalSize, vw.dagNodes, vw.ppMode, vw.extractionSrc)
          | none =>
            let n := verifiedSubs.foldl (fun acc (s : VerifiedSubproof) => acc + s.sharedNodeCount) 0
            let sz := verifiedSubs.foldl (fun acc (s : VerifiedSubproof) => acc + s.totalSize) 0
            let dn := verifiedSubs.foldl (fun acc (s : VerifiedSubproof) => acc + s.dagNodes) 0
            (subReplayHb, "", "", #[], n, sz, dn,
             if replayVerified then "subproof_dag" else "",
             if replayVerified then "subproofs" else "none")

        let subproofsJson : Array Json := verifiedSubs.map fun (sub : VerifiedSubproof) =>
          Json.mkObj [
            ("span", toJson #[sub.spanStart, sub.spanEnd]),
            ("kind", toJson sub.subKind),
            ("expr_pp", toJson sub.rootPP),
            ("rendered_replacement", toJson sub.renderedRepl),
            ("nodes", Json.arr (bindingsToJson sub.bindings)),
            ("shared_node_count", toJson sub.sharedNodeCount),
            ("total_expr_size", toJson sub.totalSize),
            ("dag_node_count", toJson sub.dagNodes),
            ("pp_mode", toJson sub.ppMode),
            ("replay_verified", toJson true),
            ("safe", toJson true)
          ]

        let tDeclEnd ← IO.monoMsNow
        emitProfile profile fullName
        IO.eprintln s!"[ExportProofDAG] decl={shortName} elab={tElab1 - tCmd0}ms extract={tDeclEnd - tElab1}ms whole={wholeAvail} replay={replayVerified} mode={ppModeStr} shared={sharedCount} dag={dagNodeCount} subs={verifiedSubs.size} hb={hbUsed}->{replayHbUsed}"

        -- Runtime measurements stay on stderr, never in the reproducible IR.
        declJsons := declJsons.push <| Json.mkObj [
          ("name", toJson fullName),
          ("short_name", toJson shortName),
          ("kind", toJson found.kindStr),
          ("decl_span", toJson #[dStart.byteIdx, dEnd.byteIdx]),
          ("proof_span", toJson #[pStart.byteIdx, pEnd.byteIdx]),
          ("available", toJson replayVerified),
          ("whole_proof_available", toJson wholeAvail),
          ("replay_verified", toJson replayVerified),
          ("extraction_source", toJson extSrcStr),
          ("pp_mode", toJson ppModeStr),
          ("shared_node_count", toJson sharedCount),
          ("total_expr_size", toJson totalExprSz),
          ("dag_node_count", toJson dagNodeCount),
          ("error", toJson errStr),
          ("root_pp", toJson rootPP),
          ("rendered_proof", toJson renderedProof),
          ("nodes", Json.arr nodesJson),
          ("subproofs", Json.arr subproofsJson)
        ]
  return declJsons

def batchVisit (rawBytes : ByteArray) (frame : PlBatch.Frame) (wanted : Array String) :
    IO (Array Json) := do
  visitFrame ((← IO.getEnv "PL_BATCH_PROFILE") == some "1") rawBytes frame wanted

end PlExportDAG
