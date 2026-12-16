module
import Lean
import all Lean.LibrarySuggestions.Basic
import all Lean.LibrarySuggestions.SymbolFrequency
import all Lean.LibrarySuggestions.SineQuaNon

open Lean Meta LibrarySuggestions LibrarySuggestions.SineQuaNon

theorem v023SuggestionOne : True := trivial
theorem v023SuggestionTwo : True := trivial

run_meta do
  let g := (← mkFreshExprMVar (mkConst ``True)).mvarId!
  -- Public `currentFile` matches upstream Lean v4.36.0 (does not apply `Config.filter`).
  let localSuggestions ← currentFile g { maxSuggestions := 2, filter := fun _ => pure false }
  unless localSuggestions.any (·.name == ``v023SuggestionOne) do
    throwError "public currentFile diverged from upstream v4.36.0 by applying Config.filter"
  -- Public `random` matches upstream Lean v4.36.0 (does not apply `Config.filter`).
  let randSuggestions ← (random (gen := ⟨37, 59⟩)) g { maxSuggestions := 2, filter := fun _ => pure false }
  unless randSuggestions.size == 2 do
    throwError "public random diverged from upstream v4.36.0 by applying Config.filter"
  let saved ← sineQuaNonTriggersIndexRef.get
  let savedUpstream ← sineQuaNonTriggersRef.get
  try
    let triggers := ({} : NameMap (List (Name × Float))).insert ``True
      [(``v023SuggestionOne, 1.0), (``v023SuggestionOne, 2.0), (``v023SuggestionTwo, 3.0)]
    let triggers := triggers.insert ``Eq [(``v023SuggestionOne, 1.0)]
    let cell ← sineQuaNonTriggersIndexRef.cell (← IndexContext.current) IndexContext.same
    cell.set (some (.pure (some triggers)))
    unless (← sineQuaNon (NameSet.ofList [``Eq]) 1).isEmpty do
      throwError "Sine Qua Non used a denied trigger"
    -- Public `sineQuaNon` preserves upstream Lean v4.36.0 semantics (duplicate theorem scores are
    -- retained and initial triggers use the default `frequencyScore` weight).
    let pubXs ← sineQuaNon (NameSet.ofList [``True]) 2
    unless pubXs.map (·.name) == #[``v023SuggestionOne, ``v023SuggestionOne] do
      throwError "public sineQuaNon diverged from upstream v4.36.0 duplicate-score behavior"
    let pubUnweighted ← sineQuaNon (NameSet.ofList [``True]) 1 1.5 0.0
    let some pubFirst := pubUnweighted[0]? | throwError "public sineQuaNon returned no suggestion"
    let trueFreq ← symbolFrequency ``True
    let expectedPubScore := 1.0 / (1.0 + 0.01 * (trueFreq + 1).toFloat.log2)
    unless pubFirst.score == expectedPubScore do
      throwError "public sineQuaNon diverged from upstream v4.36.0 initial-trigger weight"
    -- PaperLean-specific deduplicating & weighted variants stay separate from public `sineQuaNon`.
    let xs ← sineQuaNonPaperLean (NameSet.ofList [``True]) 2
    unless xs.map (·.name) == #[``v023SuggestionOne, ``v023SuggestionTwo] do
      throwError "sineQuaNonPaperLean allowed the same theorem to consume more than one slot"
    let unweighted ← sineQuaNonPaperLean (NameSet.ofList [``True]) 1 1.5 0.0
    let some first := unweighted[0]? | throwError "unweighted sineQuaNonPaperLean returned no suggestion"
    unless first.score == 1.0 do
      throwError "sineQuaNonPaperLean initial triggers ignored frequencyWeight"
    let ys ← sineQuaNonWithFilter (NameSet.ofList [``True]) 1 1.5 0.01 (fun n => pure (n == ``v023SuggestionTwo))
    unless ys.map (·.name) == #[``v023SuggestionTwo] do
      throwError "sineQuaNonWithFilter ignored the filter or charged rejected candidates to the budget"
    let zs ← (sineQuaNonSelector (depthFactor := 1.5)) g { maxSuggestions := 0 }
    unless zs.isEmpty do throwError "zero budget returned suggestions"
  finally
    sineQuaNonTriggersIndexRef.set saved
    sineQuaNonTriggersRef.set savedUpstream

-- Warming frequencies, changing a local premise policy, then asking for triggers used to
-- return forbidden declarations. Restoring the earlier environment must restore its results.
run_meta do
  let initial ← getEnv
  let marker := ``HAppend.hAppend
  let premise := ``List.append_assoc
  let includesPremise : CoreM Bool := do
    return (← sineQuaNonTheorems marker).any fun (n, _) => n == premise
  let before ← symbolFrequency marker
  unless before > 0 do throwError "missing imported marker"
  modifyEnv fun env => nameDenyListExt.addEntry env "List"
  unless isDeniedPremise (← getEnv) premise do throwError "failed to deny premise"
  if ← includesPremise then throwError "warm frequency admitted a denied premise"
  unless (← symbolFrequency marker) < before do throwError "frequency ignored the changed policy"
  setEnv initial
  unless ← includesPremise do throwError "rollback kept the denied result"
  modifyEnv fun env => triggerDenyListExt.addEntry env marker
  unless (← sineQuaNonTheorems marker).isEmpty do throwError "warm index ignored a denied trigger"
  setEnv initial
  unless ← includesPremise do throwError "rollback kept the denied trigger"

-- An older in-flight computation must finish in its own cell, even if a new revision has
-- replaced the process's cache entry. Different options receive separate cells as well.
run_meta do
  let cache : IndexCache Nat ← IO.mkRef none
  let tk ← IO.CancelToken.new
  let started ← IO.Promise.new
  let release ← IO.Promise.new
  let old ← Core.wrapAsync (fun (_ : Unit) => cache.getOrCompute do
    started.resolve ()
    IO.wait release.result!
    return 1) (some tk)
  let first ← EIO.asTask (old ())
  IO.wait started.result!
  let initial ← getEnv
  modifyEnv fun env => nameDenyListExt.addEntry env "List"
  try
    unless (← cache.getOrCompute (pure 2)) == 2 do throwError "waited on stale index"
  finally
    release.resolve ()
  let .ok 1 ← IO.wait first | throwError "old computation lost its result"
  unless (← cache.getOrCompute (pure 3)) == 2 do throwError "old computation overwrote newer index"
  withOptions (fun opts => opts.setBool `v023.suggestion.test true) do
    unless (← cache.getOrCompute (pure 4)) == 4 do throwError "options reused stale index"
  setEnv initial
  unless (← cache.getOrCompute (pure 1)) == 1 do throwError "rollback reused the wrong index"

private unsafe def importInitForSuggestions : IO Environment := do
  enableInitializersExecution
  importModules (loadExts := true) #[{ module := `Init }] {}

-- Two frontends can use different import environments in one process. The persistent
-- imported table from Std must never satisfy a query in an Init-only environment.
run_meta do
  let original ← getEnv
  let small ← importInitForSuggestions
  let symbol := `Std.HashMap.isEmpty
  unless original.contains symbol && !small.contains symbol do throwError "missing import control"
  let fullFrequency ← symbolFrequency symbol
  unless fullFrequency > 0 do throwError "expected imported Std theorems"
  try
    setEnv small
    unless (← symbolFrequency symbol) == 0 do throwError "reused the larger imports"
  finally
    setEnv original
  unless (← symbolFrequency symbol) == fullFrequency do throwError "lost the restored imports"
