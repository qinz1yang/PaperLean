/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

prelude
public import Lean.Meta.Basic
import Lean.LibrarySuggestions.Basic
import Init.System.Platform
import Lean.PaperLean.Base

/-!
# Symbol frequency

Symbol frequencies for library suggestions are computed on first use for the current environment
and options.
The imported statements are traversed in parallel tasks. Index construction does not count against
the caller's heartbeat budget. Cancellation is checked during traversal and while waiting for
another caller's computation. Once their inputs are available, the frequency and trigger maps are
built without further cancellation checks, so later queries can reuse the cached results.
-/

namespace Lean.LibrarySuggestions

/--
A process-local cache for a value that is computed at most once at a time: `none` before first
use, then a task for the value, which is `none` if the computation failed.
-/
abbrev SharedCache (α : Type) := IO.Ref (Option (Task (Option α)))

/-- Process-local cache for the relevant constants of the imported theorems. -/
builtin_initialize importedRelevantConstantsRef : SharedCache (Array (Name × Array Name)) ←
  IO.mkRef none

/-- Process-local cache for the imported symbol frequencies. -/
builtin_initialize symbolFrequencyMapRef : SharedCache (NameMap Nat) ← IO.mkRef none

/-- Exclude index preparation from heartbeat accounting, while retaining cancellation. -/
def withUncountedHeartbeats (x : CoreM α) : CoreM α := do
  Core.checkSystem "library suggestion initialization"
  let heartbeats ← IO.getNumHeartbeats
  try
    withReader (fun ctx => { ctx with maxHeartbeats := 0 }) x
  finally
    IO.setNumHeartbeats heartbeats

/-- Wait for `t`, but throw an interrupt exception as soon as the caller is cancelled. -/
def waitInterruptibly (t : Task (Option α)) : CoreM (Option α) := do
  if ← IO.hasFinished t then
    return t.get
  let some tk := (← readThe Core.Context).cancelTk? | IO.wait t
  let result : IO.Promise (Option (Option α)) ← IO.Promise.new
  tk.onSet (result.resolve none)
  BaseIO.chainTask t (fun value => result.resolve (some value)) (sync := true)
  match ← IO.wait (result.resultD none) with
  | some result => return result
  | none => throwInterruptException

/--
The value in `cache`, computed with `x` on first use. Concurrent callers wait for the first
caller's computation instead of repeating it. A computation that fails or is interrupted is not
cached, and the callers that were waiting for it compute the value themselves.
-/
partial def SharedCache.getOrCompute (cache : SharedCache α) (x : CoreM α) : CoreM α := do
  let promise : IO.Promise (Option α) ← IO.Promise.new
  let running? ← cache.modifyGet fun
    | some t => (some t, some t)
    | none => (none, some (promise.resultD none))
  if let some t := running? then
    if let some value ← waitInterruptibly t then
      return value
    return ← cache.getOrCompute x
  try
    let value ← x
    cache.set (some (.pure (some value)))
    promise.resolve (some value)
    return value
  finally
    unless ← promise.isResolved do
      cache.set none
      promise.resolve none

set_option compiler.ignoreBorrowAnnotation true in
@[extern "lean_paperlean_imported_relevant_constants"]
opaque importedRelevantConstantsHookOwned : CoreM (Array (Name × Array Name))

@[noinline] def importedRelevantConstantsHook (ctx : @& Core.Context) (s : @& IO.Ref Core.State) :
    EIO Exception (Array (Name × Array Name)) :=
  importedRelevantConstantsHookOwned ctx s

set_option compiler.ignoreBorrowAnnotation true in
@[extern "lean_paperlean_symbol_frequency_map"]
opaque symbolFrequencyMapHookOwned : CoreM (NameMap Nat)

@[noinline] def symbolFrequencyMapHook (ctx : @& Core.Context) (s : @& IO.Ref Core.State) :
    EIO Exception (NameMap Nat) :=
  symbolFrequencyMapHookOwned ctx s

/--
The relevant constants (see `Expr.relevantConstants`) of each imported theorem that library
suggestions consider, in the iteration order of `env.constants.map₁`. This is computed in parallel
tasks and cached on first use, assuming the imported environment remains fixed for the lifetime of
the process. Local declarations are not included. The array stays in memory for the rest of the
process.
-/
def importedRelevantConstants : CoreM (Array (Name × Array Name)) := fun ctx s =>
  (PaperLean.nativePath ctx).select (importedRelevantConstantsHook ctx s)
    ((importedRelevantConstantsRef.getOrCompute <| withUncountedHeartbeats do
      let env ← getEnv
      let names := env.constants.map₁.keysArray.filter fun name =>
        !isDeniedPremise env name && wasOriginallyTheorem env name
      let cancelTk? := (← readThe Core.Context).cancelTk?
      let visitChunk (chunk : Array Name) : CoreM (Array (Name × Array Name)) :=
        Meta.MetaM.run' <| withoutExporting do
          let types ← chunk.mapM fun name => return (← getConstInfo name).type
          return chunk.zip (← Expr.relevantConstantsOfEach types cancelTk?)
      -- Chunks bound the size of each task's `MetaM` caches; more chunks repeat more work.
      let nTasks := max 1 (System.Platform.Internal.getHardwareConcurrency ()).toNat
      let chunkSize := max 1 ((names.size + nTasks - 1) / nTasks)
      let mut tasks := #[]
      for i in [0:nTasks] do
        let chunk := names.extract (i * chunkSize) ((i + 1) * chunkSize)
        if chunk.isEmpty then
          continue
        -- With a token, every `Core.checkSystem` in the task would read it, and concurrent reads
        -- of one `IO.Ref` spin. `relevantConstantsOfEach` checks `cancelTk?` every 64 statements.
        let act ← Core.wrapAsync visitChunk none
        tasks := tasks.push (← EIO.asTask (act chunk))
      let mut consts := Array.mkEmpty names.size
      for task in tasks do
        match ← IO.wait task with
        | .ok chunk => consts := consts ++ chunk
        | .error e => throw e
      return consts
    ) ctx s)

/--
The symbol frequency map for imported constants. This is computed and cached on first use, assuming
the imported environment remains fixed for the lifetime of the process. Local declarations are not
included.
-/
public def symbolFrequencyMap : CoreM (NameMap Nat) := fun ctx s =>
  (PaperLean.nativePath ctx).select (symbolFrequencyMapHook ctx s)
    ((symbolFrequencyMapRef.getOrCompute <| withUncountedHeartbeats do
      return (← importedRelevantConstants).foldl (init := ∅) fun acc (_, consts) =>
        consts.foldl (init := acc) fun acc n => acc.alter n fun count => some (count.getD 0 + 1)
    ) ctx s)

/--
Return the number of times a `Name` appears
in the signatures of (non-internal) theorems in the imported environment,
skipping instance arguments and proofs.
-/
public def symbolFrequency (n : Name) : CoreM Nat :=
  return (← symbolFrequencyMap) |>.getD n 0

/-! PaperLean context-keyed caches and `freeRegions` eviction (placed after upstream code so
upstream `builtin_initialize` hygiene hashes and specializations remain identical to official). -/

/-- Keep one key alive. A replaced key's waiters still own their original computation. -/
abbrev KeyedCache (κ α : Type) := IO.Ref (Option (κ × SharedCache α))

def KeyedCache.cell (cache : KeyedCache κ α) (key : κ) (same : κ → κ → Bool) :
    BaseIO (SharedCache α) := do
  if let some (oldKey, cell) ← cache.get then
    if same key oldKey then return cell
  let fresh ← IO.mkRef none
  cache.modifyGet fun current => Id.run do
    if let some (oldKey, cell) := current then
      if same key oldKey then return (cell, current)
    return (fresh, some (key, fresh))

/-- PaperLean (M3): remove a cached entry matching `pred` and drain any in-flight computation
before transient compacted regions are freed. -/
def KeyedCache.evictIf (cache : KeyedCache κ α) (pred : κ → Bool) : BaseIO Unit := do
  let evicted? ← cache.modifyGet fun current =>
    match current with
    | some (k, cell) => if pred k then (some cell, none) else (none, current)
    | none => (none, none)
  if let some cell := evicted? then
    if let some task ← cell.get then
      discard <| IO.wait task
    cell.set none

set_option genSizeOf false in
/-- Determining relevance uses live premise filters, reducibility and Meta inference. These
inputs belong to the caller's environment and options, even when imports have not changed. -/
structure IndexContext where
  env : Environment
  opts : Options
  maxRecDepth : Nat

def IndexContext.same (a b : IndexContext) : Bool :=
  (unsafe ptrEq a.env b.env && ptrEq a.opts b.opts) && a.maxRecDepth == b.maxRecDepth

def IndexContext.current : CoreM IndexContext := do
  return ⟨← getEnv, ← getOptions, (← readThe Core.Context).maxRecDepth⟩

abbrev IndexCache (α : Type) := KeyedCache IndexContext α

/-- Only the imported name order is independent of local premise and reducibility policy. -/
builtin_initialize importedNamesRef : KeyedCache (Std.HashMap Name ConstantInfo) (Array Name) ←
  IO.mkRef none

builtin_initialize importedRelevantConstantsIndexRef : IndexCache (Array (Name × Array Name)) ←
  IO.mkRef none
builtin_initialize symbolFrequencyMapIndexRef : IndexCache (NameMap Nat) ← IO.mkRef none

builtin_initialize
  Lean.Environment.registerFreeRegionsHook fun env => do
    importedNamesRef.evictIf fun map₁ => unsafe ptrEq map₁ env.constants.map₁
    importedRelevantConstantsIndexRef.evictIf fun ctx =>
      unsafe (ptrEq ctx.env env || ptrEq ctx.env.constants.map₁ env.constants.map₁)
    symbolFrequencyMapIndexRef.evictIf fun ctx =>
      unsafe (ptrEq ctx.env env || ptrEq ctx.env.constants.map₁ env.constants.map₁)
    importedRelevantConstantsRef.set none
    symbolFrequencyMapRef.set none

/-- Memoize only in the current semantic context. Index construction starts at its own
recursion-depth origin, independent of the depth at which the first caller requested it. -/
def IndexCache.getOrCompute (cache : IndexCache α) (x : CoreM α) : CoreM α := do
  let cell ← cache.cell (← IndexContext.current) IndexContext.same
  cell.getOrCompute <| withUncountedHeartbeats <|
    withReader (fun (c : Core.Context) => { c with currRecDepth := 0 }) x

def importedNames (env : Environment) : CoreM (Array Name) := do
  let map := env.constants.map₁
  let cell ← importedNamesRef.cell map (fun a b => unsafe ptrEq a b)
  cell.getOrCompute (pure map.keysArray)

set_option compiler.ignoreBorrowAnnotation true in
@[export lean_paperlean_imported_relevant_constants]
def importedRelevantConstantsPaperLean : CoreM (Array (Name × Array Name)) := do
  let consts ← importedRelevantConstantsIndexRef.getOrCompute do
    let env ← getEnv
    let names := (← importedNames env).filter fun name =>
      !isDeniedPremise env name && wasOriginallyTheorem env name
    let cancelTk? := (← readThe Core.Context).cancelTk?
    let visitChunk (chunk : Array Name) : CoreM (Array (Name × Array Name)) :=
      Meta.MetaM.run' <| withoutExporting do
        let types ← chunk.mapM fun name => return (← getConstInfo name).type
        return chunk.zip (← Expr.relevantConstantsOfEach types cancelTk?)
    let nTasks := max 1 (System.Platform.Internal.getHardwareConcurrency ()).toNat
    let chunkSize := max 1 ((names.size + nTasks - 1) / nTasks)
    let mut tasks := #[]
    for i in [0:nTasks] do
      let chunk := names.extract (i * chunkSize) ((i + 1) * chunkSize)
      if chunk.isEmpty then
        continue
      let act ← Core.wrapAsync visitChunk none
      tasks := tasks.push (← EIO.asTask (act chunk))
    let mut consts := Array.mkEmpty names.size
    for task in tasks do
      match ← IO.wait task with
      | .ok chunk => consts := consts ++ chunk
      | .error e => throw e
    return consts
  importedRelevantConstantsRef.set (some (.pure (some consts)))
  return consts

set_option compiler.ignoreBorrowAnnotation true in
@[export lean_paperlean_symbol_frequency_map]
def symbolFrequencyMapPaperLean : CoreM (NameMap Nat) := do
  let map ← symbolFrequencyMapIndexRef.getOrCompute do
    return (← importedRelevantConstants).foldl (init := ∅) fun acc (_, consts) =>
      consts.foldl (init := acc) fun acc n => acc.alter n fun count => some (count.getD 0 + 1)
  symbolFrequencyMapRef.set (some (.pure (some map)))
  return map
