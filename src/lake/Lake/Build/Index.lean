/-
Copyright (c) 2022 Mac Malone. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone
-/
module

prelude
public import Lake.Build.Fetch
import Lake.Config.Monad
import Lake.Build.Topological
import Lake.Util.StoreInsts

/-!
# The Lake Build Index

The Lake build index is the complete map of Lake build keys to
Lake build functions, which is used by Lake to build any Lake build info.

This module leverages the index to perform topologically-based recursive builds.
-/

open Lean (Name)
open System (FilePath)

namespace Lake

/-- Recursive build function for anything in the Lake build index. -/
def recBuildWithIndex (info : BuildInfo) : FetchM (Job (BuildData info.key)) :=
  match info with
  | .target pkg target => do
    if let some decl := pkg.findTargetDecl? target then
      if h : decl.kind.isAnonymous then
        let key := BuildKey.packageTarget pkg.keyName target
        fetchOrCreate key do (decl.targetConfig h).fetchFn pkg
      else
        let kind := ⟨decl.kind, by simp [decl.target_eq_type h]⟩
        let job := Job.pure (kind := kind) <| decl.mkConfigTarget pkg
        return cast (by simp [decl.data_eq_target h]) job
    else
      error s!"invalid target '{info}': target not found in package"
  | .facet target kind data facet => do
    if let some config := (← getWorkspace).findFacetConfig? facet then
      if h : config.kind = kind then
        let recFetch := config.fetchFn <| cast (by simp [h]) data
        if config.memoize then
          let key := BuildKey.facet target facet
          fetchOrCreate key recFetch
        else
          recFetch
      else
        error s!"invalid target '{info}': \
          input target is of kind '{kind}', but facet expects '{config.kind}'"
    else
      error s!"invalid target '{info}': unknown facet '{facet}'"

set_option genSizeOf false in
set_option genInjectivity false in
inductive RecFetchHookPath where
  | upstream
  | hook

@[extern "lean_paperlean_always_hook"]
opaque recFetchHookPath {α : Type u} (x : @& α) : RecFetchHookPath := .upstream

set_option compiler.ignoreBorrowAnnotation true in
@[extern "lean_paperlean_rec_fetch_with_index"]
opaque recFetchWithIndexPaperLeanOwned (info : BuildInfo) : RecBuildM (Job (BuildData info.key))

@[noinline] def recFetchWithIndexPaperLean (info : BuildInfo)
    (pkg? : @& Option Package) (stack : CallStack BuildKey)
    (store : @& IO.Ref BuildStore) (ctx : @& BuildContext) (log : Log) :
    BaseIO (EResult Log.Pos Log (Job (BuildData info.key))) :=
  recFetchWithIndexPaperLeanOwned info pkg? stack store ctx log

/-- Recursive build function with memoization. -/
def recFetchWithIndex : (info : BuildInfo) → RecBuildM (Job (BuildData info.key)) := fun info =>
  match recFetchHookPath info with
  | .upstream => (inline <| recFetchAcyclic (β := (Job <| BuildData ·.key)) BuildInfo.key recBuildWithIndex) info
  | .hook => recFetchWithIndexPaperLean info

/--
Run a recursive Lake build using the Lake build index
and a topological / suspending scheduler.
-/
@[inline] public nonrec def FetchT.run (x : FetchT m α) : RecBuildT m α :=
  x.run recFetchWithIndex

def cacheJob (certified : Bool) (info : BuildInfo) (produce : FetchM (Job (BuildData info.key))) :
    FetchM (Job (BuildData info.key)) := do
  unless certified do return ← fetchOrCreate info.key produce
  if let some job ← fetch? info.key then return job
  let job ← produce
  PaperLean.saveSetupJob info job

def recBuildCore (certified : Bool) (info : BuildInfo) : FetchM (Job (BuildData info.key)) :=
  match info with
  | .target pkg target => do
    if let some decl := pkg.findTargetDecl? target then
      if h : decl.kind.isAnonymous then
        cacheJob certified (.target pkg target) do (decl.targetConfig h).fetchFn pkg
      else
        let kind := ⟨decl.kind, by simp [decl.target_eq_type h]⟩
        let job := Job.pure (kind := kind) <| decl.mkConfigTarget pkg
        return cast (by simp [decl.data_eq_target h]) job
    else
      error s!"invalid target '{info}': target not found in package"
  | .facet target kind data facet => do
    if let some config := (← getWorkspace).findFacetConfig? facet then
      if h : config.kind = kind then
        let recFetch := do
          if certified then PaperLean.observeSetupProvider info facet
          config.fetchFn <| cast (by simp [h]) data
        if config.memoize then
          cacheJob certified (.facet target kind data facet) recFetch
        else
          recFetch
      else
        error s!"invalid target '{info}': \
          input target is of kind '{kind}', but facet expects '{config.kind}'"
    else
      error s!"invalid target '{info}': unknown facet '{facet}'"

def recBuildObserved (info : BuildInfo) : FetchM (Job (BuildData info.key)) := do
  let job ← recBuildCore true info
  PaperLean.observeSetupResult info job
  return job

set_option compiler.ignoreBorrowAnnotation true in
@[export lean_paperlean_rec_fetch_with_index]
def recFetchWithIndexPaperLeanImpl : (info : BuildInfo) → RecBuildM (Job (BuildData info.key)) :=
  inline <| recFetchAcyclic (β := (Job <| BuildData ·.key)) BuildInfo.key recBuildObserved

def recFetchPlain : (info : BuildInfo) → RecBuildM (Job (BuildData info.key)) :=
  inline <| recFetchAcyclic (β := (Job <| BuildData ·.key)) BuildInfo.key recBuildWithIndex

/-- Select the normal memoizing dispatcher once for a run without shared setups.
The public recursive runner remains valid for standalone callers. -/
@[inline] public def PaperLean.runFetchFor [Monad m] [MonadLiftT BaseIO m] (track : Bool)
    (x : FetchT m α) : RecBuildT m α :=
  if track then
    fun pkg? stack store ctx => do
      PaperLean.registerCanonicalFetcher ctx recFetchWithIndex
      FetchT.run x pkg? stack store ctx
  else
    EquipT.run x recFetchPlain
