/-
Copyright (c) 2026 PaperLean contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

prelude
import all Lean.Environment
import Lean.PaperLean.Base
import Lean.PaperLean.GraphDiff
import Lean.Compiler.ModPkgExt
import Lean.Compiler.NameMangling
import Lean.Compiler.InitAttr
import Lean.Compiler.ExternAttr

-- (no `SizeOf` instances for PaperLean's types: an instance of a module of `Lean` would be one of
-- every environment that imports it, which Lean's searches would try)
set_option genSizeOf false
set_option genInjectivity false

/-!
The faster steps of `Lean.importModules`, which `Lean.Environment` calls through `@[extern]` hooks
(`paperleanImportModules` etc.). Each step produces exactly the objects of Lean's code for it, which
the hook passes as an argument: `PAPERLEAN_IMPORT=legacy` runs only Lean's code, and
`PAPERLEAN_IMPORT=check` runs both and fails the import if their results differ in any object.
-/

namespace Lean
open PaperLean

def checkSameAsLegacy {α : Type} (what : String) (legacy fast : α) : IO Unit := do
  if let some d := unsafe PaperLean.graphDiff legacy fast true then
    throw <| IO.userError s!"PAPERLEAN_IMPORT=check: {what} differs from the legacy import: {d}"

/--
For each name of `extNames`, the `importedEntries` that `setImportedEntries` builds for the
extension of that name: per module, the entries of the last element of `mod.entries` with that
name, or `empty`. With `persistent`, the arrays may be allocated persistent.
-/
@[extern "lean_paperlean_imported_entries_arrays"]
opaque importedEntriesArrays (mods : @& Array ModuleData) (extNames : @& Array Name)
    (empty : @& Array EnvExtensionEntry) (persistent : Bool) : Array (Array (Array EnvExtensionEntry))

/-- `setImportedEntries`, building each `importedEntries` array at once. -/
def setImportedEntriesFast (states : Array EnvExtensionState) (mods : Array ModuleData)
    (startingAt : Nat) (persistent : Bool) : IO (Array EnvExtensionState) := do
  let mut states := states
  let descrs := (← persistentEnvExtensionsRef.get)[startingAt...*].toArray
  let arrays := importedEntriesArrays mods (descrs.map (·.name)) PaperLean.noImportedEntries persistent
  for h : i in *...descrs.size do
    let entries := arrays[i]!
    -- safety: as in `modifyState`
    states := unsafe descrs[i].toEnvExtension.modifyStateImpl states fun s =>
      { s with importedEntries := entries }
  return states

/-- `setImportedIREntries` of `Lean.Environment` (upstream's, for v4.36.0's separate `.ir` parts), each
`importedEntries` array built at once by `importedEntriesArrays`. As upstream's, only an extension that some module's IR
data lists (with entries or with none) gets `importedEntries`; the others keep their states. A module that lists it has
its own entries object in the array, one that does not has `noImportedEntries`. Upstream's runs over every module's
entries in Lean and touched every module's IR data on each import (~10 ms per process for a Mathlib file, `speed-1`). -/
def setImportedIREntriesFast (states : Array EnvExtensionState) (mods : Array ModuleData) (persistent : Bool) :
    IO (Array EnvExtensionState) := do
  let mut states := states
  let descrs ← persistentEnvExtensionsRef.get
  let arrays := importedEntriesArrays mods (descrs.map (·.name)) PaperLean.noImportedEntries persistent
  for h : i in *...descrs.size do
    let entries := arrays[i]!
    unless entries.any (fun e => !unsafe ptrEq e PaperLean.noImportedEntries) do continue
    -- safety: as in `modifyState`
    states := unsafe descrs[i].toEnvExtension.modifyStateImpl states fun s =>
      { s with importedEntries := entries }
  return states

@[export lean_paperlean_set_imported_ir_entries]
def setImportedIREntriesImpl (states : Array EnvExtensionState) (mods : Array ModuleData) (persistent : Bool)
    (core : Unit → IO (Array EnvExtensionState)) : IO (Array EnvExtensionState) := do
  let mode ← importMode
  if mode == 1 then return (← core ())
  let fast ← setImportedIREntriesFast states mods persistent
  if mode == 2 then
    let legacy ← core ()
    for descr in (← persistentEnvExtensionsRef.get) do
      let l := unsafe descr.toEnvExtension.getStateImpl legacy
      let f := unsafe descr.toEnvExtension.getStateImpl fast
      -- the states themselves are not changed
      unless unsafe ptrEq l.state f.state do
        throw <| IO.userError s!"PAPERLEAN_IMPORT=check: the IR state of {descr.name} differs from the legacy import"
      checkSameAsLegacy s!"IR `importedEntries` of {descr.name}" l.importedEntries f.importedEntries
  importTimingMark "entries.ir"
  return fast

/--
Starts building the imported state of the extension named `extName` from the entries `as` on
another thread, if it is replayed and the import image has most of its entries
(`Lean.PaperLean.ImportState`, `src/paperlean/import_state.cpp`); `ScopedEnvExtension.addImportedFn`
takes the state if it gets the same entries. Called from `finalizePersistentExtensions`, which
calls `addImportedFn` for every extension.
-/
@[extern "lean_paperlean_prefetch_imported_state"]
opaque prefetchImportedState (extName : @& Name) (as : @& Array (Array EnvExtensionEntry))
    (persistent : Bool) : BaseIO Unit

@[export lean_paperlean_set_imported_entries]
def setImportedEntriesImpl (states : Array EnvExtensionState) (mods : Array ModuleData)
    (startingAt : Nat) (persistent : Bool) (core : Unit → IO (Array EnvExtensionState)) :
    IO (Array EnvExtensionState) := do
  let mode ← importMode
  if mode == 1 then return (← core ())
  let fast ← setImportedEntriesFast states mods startingAt persistent
  if mode == 2 then
    let legacy ← core ()
    for descr in (← persistentEnvExtensionsRef.get)[startingAt...*] do
      let l := unsafe descr.toEnvExtension.getStateImpl legacy
      let f := unsafe descr.toEnvExtension.getStateImpl fast
      -- the states themselves are not changed
      unless unsafe ptrEq l.state f.state do
        throw <| IO.userError s!"PAPERLEAN_IMPORT=check: the state of {descr.name} differs from the legacy import"
      checkSameAsLegacy s!"`importedEntries` of {descr.name}" l.importedEntries f.importedEntries
  importTimingMark "entries"
  return fast

/-- Waits for the replays of `prefetchImportedState` of this thread that were not taken and releases them. -/
@[extern "lean_paperlean_drop_prefetched_replays"]
opaque dropPrefetchedReplays (env : @& Environment) : BaseIO Unit

/--
The extensions whose `addImportedFn` is a pure function of their entries and of the environment's
header, so that it can run before the extensions registered before them are finalized.

The folds are started in this order: the workers that run them are shared with the import's replays
(`importWorker.admitted`), and a fold that finds none runs later on the importing thread, so the
folds that are worth most come first. The three extensions that the list had first are kept first:
their folds are started as before, whether or not the ones below are there.

Each extension added below is a `SimplePersistentEnvExtension` or a `SimpleScopedEnvExtension`
(`Lean.Environment`, `Lean.ScopedEnvExtension`), whose `addImportedFn` folds a pure `σ → α → σ`
and a pure `σ → σ` over the extension's own entries and reads nothing else:

* `registerSimplePersistentEnvExtension` registers `addImportedFn := fun as => pure ([], descr.addImportedFn as)`
  with `descr.addImportedFn : Array (Array α) → σ` a pure function of `as`;
* `registerSimpleScopedEnvExtension` registers `PaperLean.addImportedFnFast` with
  `ofOLeanEntry := fun _ a => return a`, `mkInitial := return descr.initial` and the pure
  `descr.addEntry`/`descr.finalizeImport`, so its fold is `mkInitial` and `addEntry` over `as`.

Neither reads the environment (`ctx.env`), the options, or another extension's state, and neither
has an effect, so computing the state on another thread before the extensions registered before it
are finalized gives the same objects, has nothing observable, and cannot fail where the fold on the
importing thread would not (`patches/1.md` names each extension with its evidence).
-/
def pureImportedFolds : Array String := #[
  "_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.specCacheExt",
  "_private.Lean.Namespace.0.Lean.namespacesExt",
  "Lean.Meta.Match.Extension.extension",
  -- (mean wall per module of the 128 small modules of `dev10` with `PAPERLEAN_IMPORT_TIMING=1`,
  -- in the order in which their folds are started: 7.0, 5.8, 0.8 ms, then at most 0.4 ms)
  "Lean.Meta.Grind.grindExt",
  "Lean.errorExplanationExt",
  "cbvEvalExt",
  "Lean.aliasExtension",
  "Lean.classExtension",
  "Lean.Meta.Ext.extExtension",
  "specMap",
  "Lean.indirectModUseExt",
  "Lean.Compiler.CSimp.ext",
  "Lean.Meta.congrExtension",
  "Lean.Meta.Monotonicity.monotoneExt",
  "internalSpecMap"]

/-- The results of `addImportedFn` that `prefetchImportedStates` computes in the background. -/
builtin_initialize importedFoldsRef :
    IO.Ref (Array (Name × Array (Array EnvExtensionEntry) × Task (Except IO.Error EnvExtensionState))) ←
  IO.mkRef #[]

/--
Loads the native libraries of `PAPERLEAN_NATIVE_LIBS` that are verified for imported modules of `env`
(`src/paperlean/native_libs.cpp`) before the interpreter first runs for `env`, and starts using them
for those modules of `env` on this thread until `endNativeInit`. Does nothing, and allocates nothing,
if the variable is not set.
-/
@[extern "lean_paperlean_load_native_libs"]
opaque loadNativeLibs (env : @& Environment) (opts : @& Options) : BaseIO Unit

/-- What `loadNativeLibs` needs to know about the imported modules of an environment, by module index. -/
structure NativeImportInfo where
  names : Array Name
  /-- Whether `runInitAttrForMod` runs the module's runtime initializer, not only its compile-time
  initializer. -/
  runtimeInit : Array Bool
  /-- Whether the module has `[init]` declarations that its runtime initializer runs: those not
  marked `meta` in a `module`, all of them otherwise, whose initializers run every phase. -/
  hasInit : Array Bool
  /-- The name of the module's initializer for all phases; those for run time and compile time add
  a prefix (`mkModuleInitializationFunctionName`). -/
  inits : Array String
  /-- Its direct imports: twice the module index (`names.size` for a module that is not imported),
  plus one for a `meta import` in a `module` (otherwise initializers run every phase). -/
  imports : Array (Array Nat)
  /-- Whether the module's native code can do what the interpreter does not, so that neither it nor
  that of the modules that import it is used: it declares `@[extern]` functions (the interpreter
  calls none of a package's, their native code calls whatever has the symbol) or has
  `builtin_initialize` declarations (only its native initializer runs them), or it may, as the
  import has only its IR, which tells neither (a library's manifest records it from all of the
  module's data). -/
  nativeDiffers : Array Bool
  /-- The package of the module, empty if it has none: its symbols then have the package's prefix
  (`mkPackageSymbolPrefix`), which Lean's own symbols do not. -/
  packages : Array String
  /-- Whether the module has `[init]` declarations marked `meta` and others: its native
  initializers run them in another order than the interpreter. -/
  mixedInits : Array Bool
  /-- Whether the environment is that of a `module`: `runInitAttrForMod` then runs the initializers
  for run time and compile time instead of that for all phases. -/
  isModule : Bool

@[export lean_paperlean_native_import_info]
def nativeImportInfo (env : Environment) (opts : Options) : NativeImportInfo :=
  let isModule := env.header.isModule
  let inServer := opts.getBool `Elab.inServer
  let mods := env.header.modules
  { names := env.header.moduleNames
    runtimeInit := mods.map fun mod => !isModule || inServer || mod.irPhases != .runtime
    hasInit := mods.mapIdx fun idx _ =>
      let runtime := fun ((decl, _) : Name × Name) => !isModule || !isMarkedMeta env decl
      (regularInitAttr.ext.getModuleEntries env idx).any runtime ||
        (regularInitAttr.ext.getModuleIREntries env idx).any runtime
    inits := mods.mapIdx fun idx mod =>
      mkModuleInitializationFunctionName mod.module (env.getModulePackageByIdx? idx)
    imports := env.header.moduleData.map fun d =>
      d.imports.map fun i =>
        2 * ((env.getModuleIdx? i.module).map (·.toNat)).getD mods.size + if isModule && i.isMeta then 1 else 0
    nativeDiffers := mods.mapIdx fun idx mod =>
      !mod.hasData || !(externAttr.ext.getModuleEntries env idx).isEmpty ||
        !(builtinInitAttr.ext.getModuleEntries env idx).isEmpty
    packages := mods.mapIdx fun idx _ => (env.getModulePackageByIdx? idx).getD ""
    mixedInits := mods.mapIdx fun idx _ =>
      let inits := regularInitAttr.ext.getModuleEntries env idx ++ regularInitAttr.ext.getModuleIREntries env idx
      inits.any (isMarkedMeta env ·.1) && inits.any (!isMarkedMeta env ·.1)
    isModule }

/-- The imported modules of `env` and their packages, empty for a module without one: what an import
without native libraries needs of `NativeImportInfo`, which takes long for many modules. -/
@[export lean_paperlean_import_packages]
def importPackages (env : Environment) : Array Name × Array String :=
  (env.header.moduleNames, env.header.modules.mapIdx fun idx _ => (env.getModulePackageByIdx? idx).getD "")

/-- The initializer of the imported module `idx` that `runInitAttrForMod` looks up last, whose symbol
tells whether something loaded the module's native code. -/
@[export lean_paperlean_module_init_symbol]
def moduleInitSymbol (env : Environment) (idx : Nat) : String :=
  -- (`EnvironmentHeader.moduleNames` maps all imported modules: an array per call)
  let name := mkModuleInitializationFunctionName env.header.modules[idx]!.module (env.getModulePackageByIdx? idx)
  if env.header.isModule then "meta_" ++ name else name

/-- Whether `n` is marked `meta` in `env`; then a module's compile-time initializer initializes it. -/
@[export lean_paperlean_is_meta_const]
def isMetaConst (env : Environment) (n : Name) : Bool := isMarkedMeta env n

/-- The module of the imported constant `n` of `env`, `.anonymous` if `n` is not imported. -/
@[export lean_paperlean_const_module_name]
def constModuleName (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  -- (`EnvironmentHeader.moduleNames` maps all imported modules: an array per call)
  | some idx => env.header.modules[idx]?.map (·.module) |>.getD .anonymous
  | none => .anonymous

/-- Whether the imported declaration `n` of the module `idx - 1` of `env` is an `[init]` declaration:
by `getInitFnNameFor?` (the exported attribute entries), or by that module's `.ir` entries of
`regularInitAttr`, which alone have the attribute of a non-`meta` `initialize` of a `module`
(`registerInitAttrUnsafe.filterExport`). Only that module's entries are searched. -/
@[export lean_paperlean_imported_has_init]
def importedHasInit (env : Environment) (n : Name) (idx : UInt32) : Bool :=
  (getInitFnNameFor? env n).isSome ||
    (idx != 0 && idx.toNat - 1 < env.header.modules.size &&
      (regularInitAttr.ext.getModuleIREntries env (idx.toNat - 1)).any fun (d, f) => d == n && !f.isAnonymous)

/-- The module index of the imported constant `n` of `env` plus one, `0` if `n` is not imported. -/
@[export lean_paperlean_const_module_idx]
def constModuleIdx (env : Environment) (n : Name) : UInt32 :=
  match env.getModuleIdxFor? n with
  | some idx => idx.toUInt32 + 1
  | none => 0

/-- Ends the use of the native module initializers that `loadNativeLibs` allowed for `env`. -/
@[extern "lean_paperlean_end_native_init"]
opaque endNativeInit (env : @& Environment) : BaseIO Unit

-- Shared with the C++ image replay workers. A missed slot leaves the fold on the
-- existing synchronous import path; acquisition never blocks the importing thread.
@[extern "lean_paperlean_start_import_fold"]
opaque startImportFold (extName : @& Name) (act : BaseIO (Except IO.Error EnvExtensionState)) :
    BaseIO (Option (Task (Except IO.Error EnvExtensionState)))
/-- `startImportFold`, leaving `reserve` workers free (for the image replays started after the folds). -/
@[extern "lean_paperlean_start_import_fold_reserving"]
opaque startImportFoldReserving (extName : @& Name) (act : BaseIO (Except IO.Error EnvExtensionState))
    (reserve : UInt32) : BaseIO (Option (Task (Except IO.Error EnvExtensionState)))
/-- The workers the pure folds leave to the image replays started after them: those of the instances and
the default simp set (fewer if the import image has fewer states that large), at most half of them; none
without an image. -/
@[extern "lean_paperlean_import_replay_reserve"]
opaque importReplayReserve : BaseIO UInt32
@[extern "lean_paperlean_release_import_worker"]
opaque releaseImportWorker : BaseIO Unit

@[export lean_paperlean_prefetch_imported_states]
def prefetchImportedStatesImpl (env : Environment) (opts : Options) (startingAt : Nat)
    (persistent : Bool) : BaseIO Unit := do
  if (← importMode) == 1 then return
  let states := env.base.private.extensions
  let descrs := (← persistentEnvExtensionsRef.get)[startingAt...*].toArray
  -- The pure folds first, then the native libraries, then the image replays (only the replayed kinds with an image
  -- start one: the simp sets and the instances, the largest states, e.g. `Init`'s simp set of ~10,000 entries), as in
  -- 0.2.4. The folds leave the replays their workers (`importReplayReserve`): otherwise the replay of the default simp
  -- set found all 8 workers taken by folds (v4.36.0 has more of them) and ran on the importing thread instead
  -- (`import_state.sh`, ctest-5). Replays started before the native libraries instead (the order for this reason
  -- from ctest-5 until speed-1) ran beside their loading and slowed it: 2.8 ms more per process (paired, 400
  -- Mathlib headers, `ops/eval/import_env_ab.sh`). A replay or fold without a worker runs on this thread as before.
  -- only in an environment marked persistent, which the task does not need to mark
  if persistent then
    let reserve ← importReplayReserve
    -- the folds to start, in the order of `pureImportedFolds` (which has the ones worth most
    -- first: the workers are shared, and a fold that finds none is computed by the loop below)
    let folds : Array (Nat × PersistentEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState) :=
      descrs.filterMap fun descr =>
        (pureImportedFolds.idxOf? descr.name.toString).map fun prio => (prio, descr)
    for (_, descr) in folds.qsort (fun a b => a.1 < b.1) do
      let as := (unsafe descr.toEnvExtension.getStateImpl states).importedEntries
      let fold : IO EnvExtensionState := do
        try descr.addImportedFn as { env, opts }
        finally releaseImportWorker
      if let some task ← startImportFoldReserving descr.name fold.toBaseIO reserve then
        importedFoldsRef.modify (·.push (descr.name, as, task))
  -- The core folds and the replays do not use native libraries; the interpreter first runs after they are loaded.
  if startingAt == 0 then
    loadNativeLibs env opts
  for descr in descrs do
    let as := (unsafe descr.toEnvExtension.getStateImpl states).importedEntries
    prefetchImportedState descr.name as persistent

/-- The result of `addImportedFn` of the extension named `extName` for the entries `as`, if it was
computed in the background. -/
def takeImportedFold (extName : Name) (as : Array (Array EnvExtensionEntry)) :
    BaseIO (Option (Except IO.Error EnvExtensionState)) := do
  let folds ← importedFoldsRef.get
  let some i := folds.findIdx? fun (n, as', _) => n == extName && unsafe ptrEq as as' | return none
  importedFoldsRef.modify fun folds => folds.filter fun (_, as', _) => !unsafe ptrEq as as'
  return some (← IO.wait folds[i]!.2.2)

/--
Runs `act`, in which the outermost evaluations by the interpreter for `env` and `opts` share the
interpreter's symbol cache, which depends only on the environment (unless `PAPERLEAN_IMPORT=legacy`).
-/
@[extern "lean_paperlean_with_import_interpreter"]
opaque withImportInterpreter {α : Type} [Nonempty α] (env : @& Environment) (opts : @& Options)
    (act : BaseIO α) : BaseIO α

/--
Checks, under `PAPERLEAN_IMPORT_CHECK_FOLDS=1`, that the state `prefetchImportedStates` computed for
`extName` is the one `addImportedFn` computes on this thread: a fold that is not a pure function of
its entries (which reads the environment, or has an effect) gives other objects, or fails on one of
the two paths. `PAPERLEAN_IMPORT_CHECK_FAULT=fold` corrupts the state of the background fold, for
the test to see that the comparison runs.
-/
def checkImportedFold (extName : Name) (env : Environment) (opts : Options)
    (fold : Unit → IO EnvExtensionState) (background : Except IO.Error EnvExtensionState) : IO Unit := do
  if (← IO.getEnv "PAPERLEAN_IMPORT_CHECK_FOLDS") != some "1" then return
  let background : Except IO.Error EnvExtensionState :=
    match background, (← IO.getEnv "PAPERLEAN_IMPORT_CHECK_FAULT") with
    | .ok state, some "fold" => .ok (unsafe unsafeCast #[state])
    | .ok state, some "parser" => if extName == `Lean.Parser.parserExtension then .ok (unsafe unsafeCast #[state]) else .ok state
    | result, _ => result
  let here : Except IO.Error EnvExtensionState ←
    (withImportInterpreter env opts (fold ()).toBaseIO : BaseIO _)
  match background, here with
  | .ok background, .ok here =>
    if extName == `Lean.Parser.parserExtension then
      -- (computed in the environment at its start, `startInitDependentFolds`: interpreted parsers captured that one)
      if let some d := unsafe PaperLean.graphDiffModuloStubEnv here background true then
        throw <| IO.userError s!"PAPERLEAN_IMPORT=check: the state of `addImportedFn` of {extName} differs from the legacy import: {d}"
    else
      checkSameAsLegacy s!"the state of `addImportedFn` of {extName}" here background
  | .ok _, .error e | .error e, .ok _ =>
    throw <| IO.userError s!"PAPERLEAN_IMPORT_CHECK_FOLDS: `addImportedFn` of {extName} fails on one path only: {e}"
  | .error _, .error _ => pure ()

@[export lean_paperlean_imported_extension_state]
def importedExtensionStateImpl (extName : Name) (as : Array (Array EnvExtensionEntry))
    (env : Environment) (opts : Options) (fold : Unit → IO EnvExtensionState) : IO EnvExtensionState := do
  let result ← match ← takeImportedFold extName as with
    | some result => do checkImportedFold extName env opts fold result; pure result
    | none => (withImportInterpreter env opts (fold ()).toBaseIO : BaseIO _)
  if ← importTimingEnabled then importTimingMark s!"ext {extName}"
  match result with
  | .ok state => pure state
  | .error e => throw e

/-- Whether a `--load-dynlib` or `--plugin` library was loaded: its initializers may have registered extensions
before an import starts, whose `addImportedFn` the parser state could be read by. -/
@[extern "lean_paperlean_dynlib_loaded"]
opaque dynlibLoaded : BaseIO Bool

/-- Marks persistent the objects reachable from `a` that only this thread references, without entering multi-threaded
or persistent ones (`lean_paperlean_mark_fresh_persistent`, `src/runtime/object.cpp`). -/
@[extern "lean_paperlean_mark_fresh_persistent"]
opaque markFreshPersistent {α : Type} [Nonempty α] (a : α) : BaseIO α

/-- `false` once `startInitDependentFolds` ran in this process: only the first import's
`finalizePersistentExtensions` starts with the extensions of Lean alone (and of nothing loaded by `dynlibLoaded`). -/
builtin_initialize firstInitDependentFoldsRef : IO.Ref Bool ← IO.mkRef true

/--
`PaperLean.startInitDependentFolds`: starts the fold of `Lean.Parser.parserExtension` (`addImportedParserEntries`) on
an import worker, called by `finalizePersistentExtensions` right after `runInitAttrs` with the environment it started
with, `env`.

What the fold reads, and why each is complete when it starts (`patches/01-parser-fold-background.md` of
`paperlean-20211`):
* its entries (`importedEntries` in `env`) and `env.header` (`hasRepeatedParserTokens`): set before finalization;
* imported constants (`Environment.find?`, the constant maps) and the IR, `[extern]`, `[implemented_by]`, `[init]` and
  `meta` data of imported declarations, read by the interpreter through the extensions' `importedEntries` (by module
  index), never through a finalized state: set before finalization, so `env` gives the same answers as the later
  environment of the foreground fold;
* `[init]` values (the interpreter's table) and native module initializers (native constants such as compiled
  `Parser`s): stored by `runInitAttrs` (natively, in the modules `loadNativeLibs` approved, or interpreted): complete
  now; nothing stores them after `runInitAttrs`;
* `parserAliasesRef` (`register_parser_alias` in imported `initialize`s, run by `runInitAttrs`) and the builtin
  parser tables (`mkInitial`; set by Lean's own initialization, flushed at the start of the import): complete now;
* `opts`: not changed.
Its effects: `flushBuiltinTokens` (finds no pending lists, as the builtin registrations were flushed by
`mkInitialExtensionStates`), interpreter caches (thread-safe), `panic!` messages of `addEntryImpl` (none known).
Its errors are rethrown where the foreground fold throws them (`importedExtensionStateImpl`, and `finalizePersistentExtensions`
takes a deferred state before rethrowing a later extension's error). `PAPERLEAN_IMPORT_CHECK_FOLDS=1` recomputes the
state on the importing thread where it is taken and compares the two.
`PAPERLEAN_PARSER_FOLD`: `0` off, `turn` taken at its turn, otherwise taken late (only in the process's first such
import and without `dynlibLoaded`); `early` (a test of the check only) starts it before the finalization, before
`runInitAttrs`, and takes it at its turn. `PAPERLEAN_IMPORT_CHECK_FAULT=parser` corrupts only this fold's state.
-/
@[export lean_paperlean_start_init_dependent_folds]
def startInitDependentFoldsImpl (env : Environment) (opts : Options) (persistent early : Bool) : BaseIO UInt8 := do
  let mode ← IO.getEnv "PAPERLEAN_PARSER_FOLD"
  -- (`early`: a test of the check, which starts the fold before `runInitAttrs` and takes it at its turn)
  if early != (mode == some "early") then return 0
  let first ← firstInitDependentFoldsRef.swap false
  if (← importMode) == 1 || !persistent then return 0
  if mode == some "0" then return 0
  let some descr := (← persistentEnvExtensionsRef.get).find? (·.name == `Lean.Parser.parserExtension) | return 0
  let as := (unsafe descr.toEnvExtension.getStateImpl env.base.private.extensions).importedEntries
  -- (the state is made persistent with the environment at the end of the import anyway: marked here, on the worker,
  -- the task manager does not mark it multi-threaded, and `markPersistent` at the end of the import skips it)
  let persist := (← IO.getEnv "PAPERLEAN_PARSER_FOLD_PERSIST") != some "0"
  let fold : IO EnvExtensionState := do
    try
      let state ← IO.ofExcept (← (withImportInterpreter env opts (descr.addImportedFn as { env, opts }).toBaseIO : BaseIO _))
      if persist then markFreshPersistent state else pure state
    finally releaseImportWorker
  let some task ← startImportFold descr.name fold.toBaseIO | return 0
  importedFoldsRef.modify (·.push (descr.name, as, task))
  let late := !(early || mode == some "turn" || !first || (← dynlibLoaded))
  if ← importTimingEnabled then importTimingMark s!"parser fold started late={late} first={first}"
  return if late then 2 else 1

@[export lean_paperlean_drop_prefetched_states]
def dropPrefetchedStatesImpl (env : Environment) : BaseIO Unit := do
  endNativeInit env
  dropPrefetchedReplays env
  -- the folds of this environment's extensions that were not taken, which finish on their own
  let states := env.base.private.extensions
  let mine ← (← persistentEnvExtensionsRef.get).filterMapM fun descr => do
    if descr.toEnvExtension.idx < states.size then
      return some (unsafe descr.toEnvExtension.getStateImpl states).importedEntries
    return none
  importedFoldsRef.modify fun folds => folds.filter fun (_, as, _) => !mine.any (unsafe ptrEq · as)

/--
Resolves an imported constant `cinfo` whose name is already in `map` with `prev` as in
`finalizeImport`: `1` if `cinfo` replaces `prev`, `2` if the import fails (only if `checkError`),
`0` if `prev` stays.
-/
@[export lean_paperlean_import_resolve_duplicate]
def resolveImportedDuplicate (map : Std.HashMap Name ConstantInfo) (cinfo prev : ConstantInfo)
    (checkError : Bool) : UInt8 :=
  if subsumesInfo map cinfo prev then 1
  else if checkError && !subsumesInfo map prev cinfo then 2
  else 0

/--
The private constant map and `const2ModIdx` that the fold in `finalizeImport` builds starting from
`emptyWithCapacity` of the given capacities; also the module index and name for which the fold
calls `throwAlreadyImported`, if any, in which case the maps are those at that point. `none` if the
capacities are out of range. With `persistent`, new objects may be allocated persistent.
-/
@[extern "lean_paperlean_build_private_constant_maps"]
opaque buildPrivateConstantMaps (moduleData irData : @& Array ModuleData)
    (privateCapacity c2mCapacity : @& Nat) (persistent : Bool) :
    Option (Std.HashMap Name ConstantInfo × Std.HashMap Name ModuleIdx × Option (Nat × Name))

/-- The public constant map of `finalizeImport` for the given module data, as `buildPrivateConstantMaps`. -/
@[extern "lean_paperlean_build_public_constant_map"]
opaque buildPublicConstantMap (datas : @& Array ModuleData) (capacity : @& Nat)
    (persistent : Bool) : Option (Std.HashMap Name ConstantInfo)

/-- `buildPrivateConstantMaps` and, with `buildPublic`, `buildPublicConstantMap publicDatas`, built
concurrently where possible: the public map is `none` if it was not built here, and both are `none`
if the private fold fails on the concurrent path (the caller folds then). -/
@[extern "lean_paperlean_build_constant_maps"]
opaque buildConstantMaps (moduleData irData publicDatas : @& Array ModuleData)
    (privateCapacity c2mCapacity publicCapacity : @& Nat) (persistent buildPublic : Bool) :
    Option (Std.HashMap Name ConstantInfo × Std.HashMap Name ModuleIdx × Option (Nat × Name)) ×
      Option (Std.HashMap Name ConstantInfo)

/--
The private constant map and `const2ModIdx` of `finalizeImport` built faster, with the module index
and name for which its fold calls `throwAlreadyImported`, if any (`none` if `finalizeImport` builds
them by its fold: `PAPERLEAN_IMPORT=legacy`, capacities out of range, or a failing fold on the
concurrent path), and, for a module, the public constant map of `publicConstantMapImpl`, built
concurrently where possible; the public map is `none` if it was not built here.
-/
@[export lean_paperlean_constant_maps]
def constantMapsImpl (moduleData irData : Array ModuleData) (modules : Array ImportedModule)
    (privateCapacity c2mCapacity publicCapacity : Nat) (persistent isModule : Bool) :
    IO (Option (Std.HashMap Name ConstantInfo × Std.HashMap Name ModuleIdx × Option (Nat × Name)) ×
      Option (Std.HashMap Name ConstantInfo)) := do
  if (← importMode) == 1 then
    importTimingMark "constants.private"
    return (none, none)
  let publicDatas := if isModule then
    modules.filterMap fun mod => if mod.isExported then mod.publicModule? else none
  else #[]
  let r := buildConstantMaps moduleData irData publicDatas privateCapacity c2mCapacity publicCapacity
    persistent isModule
  importTimingMark "constants.private"
  return r

/-- `m`, or with `PAPERLEAN_IMPORT_CHECK_FAULT=maps`, `m` without an entry: a defect of the faster import,
for the tests to see that `PAPERLEAN_IMPORT=check` reports it. -/
def withCheckFault (m : Std.HashMap Name ConstantInfo) :
    BaseIO (Std.HashMap Name ConstantInfo) := do
  if (← IO.getEnv "PAPERLEAN_IMPORT_CHECK_FAULT") == some "maps" then
    if let some n := m.keys.head? then return m.erase n
  return m

/-- `PAPERLEAN_IMPORT=check`: fails if the maps built faster differ from those of the fold, which
did not fail. -/
@[export lean_paperlean_check_private_constant_maps]
def checkPrivateConstantMapsImpl
    (fast : Std.HashMap Name ConstantInfo × Std.HashMap Name ModuleIdx × Option (Nat × Name))
    (privateConstantMap : Std.HashMap Name ConstantInfo) (const2ModIdx : Std.HashMap Name ModuleIdx) :
    IO Unit := do
  if fast.2.2.isSome then throw <| IO.userError "PAPERLEAN_IMPORT=check: only the fast import fails"
  checkSameAsLegacy "the private constant map" privateConstantMap (← withCheckFault fast.1)
  checkSameAsLegacy "`const2ModIdx`" const2ModIdx fast.2.1

/-- The public constant map of `finalizeImport` built faster; `none` if `finalizeImport` builds it by
its fold (`PAPERLEAN_IMPORT=legacy`, not a module, or capacity out of range). -/
@[export lean_paperlean_public_constant_map]
def publicConstantMapImpl (modules : Array ImportedModule) (capacity : Nat)
    (isModule persistent : Bool) : IO (Option (Std.HashMap Name ConstantInfo)) := do
  let r := if (← importMode) == 1 || !isModule then none else
    let datas := modules.filterMap fun mod => if mod.isExported then mod.publicModule? else none
    buildPublicConstantMap datas capacity persistent
  importTimingMark "constants.public"
  return r

/-- `PAPERLEAN_IMPORT=check`: fails if the public constant map built faster differs from the fold's. -/
@[export lean_paperlean_check_public_constant_map]
def checkPublicConstantMapImpl (fast fold : Std.HashMap Name ConstantInfo) : IO Unit := do
  checkSameAsLegacy "the public constant map" fold (← withCheckFault fast)

/-!
`fastImportModules` computes the result of `importModulesCore` reading the modules of olean packs
(`LEAN_OLEAN_PACK`) from the packs' module tables instead of their `.olean` files: the imports of a
packed module come from the table, which also identifies the module, and its files are served from
the pack without searching for them, and before checking that they did not change since packing:
other threads check them meanwhile, and the traversal ends by waiting for the checks
(`packJoin`). Other modules are read as in `importModulesCore`. When the tables do not suffice, or a
packed file changed, it throws, and `importModules` uses `importModulesCore` instead.
-/

/-- The packed module named `name` whose imports are in its pack's table, if any (`noPackModule`). -/
@[extern "lean_paperlean_pack_module_find"]
opaque packModuleFind (name : @& Name) : UInt32
/-- Whether some olean pack is in use. -/
@[extern "lean_paperlean_packs_loaded"]
opaque packsLoaded : BaseIO Bool
/-- Records search-path roots for pack file reads, before either traversal. -/
@[extern "lean_paperlean_pack_search_path"]
opaque packSearchPath (paths : @& Array String) : BaseIO Unit
/-- Whether aliases keep the table traversal's choice of packed files unambiguous. -/
@[extern "lean_paperlean_pack_aliases_unambiguous"]
opaque packAliasesUnambiguous : BaseIO Bool
/--
With `wait`, whether no file of the packed modules that `packModuleParts` served to this thread
before checking them changed since packing, checking them (other threads check them meanwhile);
forgets them.
-/
@[extern "lean_paperlean_pack_join"]
opaque packJoin (wait : Bool) : BaseIO Bool
/-- Starts an import: what is known about the files of the olean packs is forgotten, as Lean reads
them again. -/
@[extern "lean_paperlean_pack_next_import"]
opaque packNextImport : BaseIO Unit
/-- Starts a fast import on this thread, which `packJoin` ends: the files it reads are counted
(`OLeanPack.stats`) if it succeeds. -/
@[extern "lean_paperlean_pack_begin_import"]
opaque packBeginImport : BaseIO Unit
@[extern "lean_paperlean_pack_module_num_edges"]
opaque packModuleNumEdges (m : UInt32) : UInt32
/-- The module imported by the `j`-th import of `m` if it is in the same pack (`noPackModule`). -/
@[extern "lean_paperlean_pack_module_edge_target"]
opaque packModuleEdgeTarget (m j : UInt32) : UInt32
/-- The `j`-th import of `m`, with the fields of its `Import` object. -/
@[extern "lean_paperlean_pack_module_edge_import"]
opaque packModuleEdgeImport (m j : UInt32) : Import
/-- `importAll`, `isExported` and `isMeta` of the `j`-th import of `m`, as bits 0, 1 and 2. -/
@[extern "lean_paperlean_pack_module_edge_flags"]
opaque packModuleEdgeFlags (m j : UInt32) : UInt8
/-- The paths of the packed `.olean` and IR files of `m`, in their order in their chains. -/
@[extern "lean_paperlean_pack_module_paths"]
opaque packModulePaths (m : UInt32) : Array String × Array String
/-- The root of the files of `m` and its package (the first component of its name). -/
@[extern "lean_paperlean_pack_module_package"]
opaque packModulePackage (m : UInt32) : String × String
@[extern "lean_paperlean_pack_module_is_module"]
opaque packModuleIsModule (m : UInt32) : Bool
@[extern "lean_paperlean_pack_module_has_ir"]
opaque packModuleHasIR (m : UInt32) : Bool
/-- The first `count` parts of the `.olean` (or IR) chain of `m`, if they can be served; if they are
not checked yet, `packJoin` checks them. -/
@[extern "lean_paperlean_pack_module_parts"]
opaque packModuleParts (m : UInt32) (ir : Bool) (count : UInt32) (readRoot? : @& Option String) :
    BaseIO (Option (Array (ModuleData × CompactedRegion)))

def noPackModule : UInt32 := 0xffffffff

-- (local: an instance of a module of `Lean` would be one of every environment that imports it)
local instance : Inhabited ImportedModule :=
  ⟨{ toEffectiveImport := default, parts := #[], irParts := #[], needsIRTrans := false }⟩

structure FastImportState where
  records : Array ImportedModule := #[]
  /-- Indices into `records` in the order of `ImportState.moduleNames`. -/
  order : Array Nat := #[]
  byPack : Std.HashMap UInt32 Nat := {}
  byName : Std.HashMap Name Nat := {}
  /-- For packed modules found via the search path: whether the search path finds their package
  in their pack root, by pack root and package (`root/package`). -/
  packageRoots : Std.HashMap String (Option String) := {}
  /-- The regions read from files, to be freed if the traversal is abandoned. -/
  read : List CompactedRegion := []
  /-- The result of `readIRPartsOfMod` for modules without IR files. `importModulesCore` reads
  them again at every later import of such a module, with the same result. -/
  noIR : Std.HashMap Name (Array (ModuleData × CompactedRegion)) := {}

abbrev FastImportM := StateRefT FastImportState IO

def fastImportFail {α} (why : String) : FastImportM α :=
  throw <| IO.userError s!"fast import not applicable: {why}"

/-- Whether two paths name the same directory, including through symbolic links. -/
def samePackDirectory (a b : System.FilePath) : IO Bool := do
  try return (← IO.FS.realPath a) == (← IO.FS.realPath b)
  catch _ => return false

/-- The search-path root from which Lean reads packed module `m`, if it is servable. `some none`
uses the stored pack paths; `some (some root)` keeps an alias spelling and checks alias identities. -/
def packModuleReadRoot (m : UInt32) (artsOf : Std.HashMap UInt32 (ImportArtifacts × Option String)) :
    FastImportM (Option (Option String)) := do
  if let some (_, readRoot?) := artsOf[m]? then return some readRoot?
  let (root, pkg) := packModulePackage m
  let dir := root ++ "/" ++ pkg
  let keepRoot (readRoot : String) : Option String := if readRoot == root then none else some readRoot
  if let some readRoot? := (← get).packageRoots[dir]? then return readRoot?.map keepRoot
  let sp ← searchPathRef.get
  let readRoot? ← match ← sp.findWithExt "olean" (.mkSimple pkg) with
    | some p =>
      if p.toString == dir ++ ".olean" then pure (some root)
      else if ← samePackDirectory (p.parent.getD ".") (System.FilePath.mk root) then
        pure (some ((p.parent.map (·.toString)).getD ""))
      else pure none
    | none => pure none
  modify fun s => { s with packageRoots := s.packageRoots.insert dir readRoot? }
  return readRoot?.map keepRoot

partial def fastImportModules (imports : Array Import) (globalLevel : OLeanLevel)
    (arts : NameMap ImportArtifacts) (isExported : Bool)
    (artsOf : Std.HashMap UInt32 (ImportArtifacts × Option String))
    (reuse : Option ImportState := none) : FastImportM Unit := do
  goArray imports (importAll := true) (isExported := isExported) (needsData := true) (needsIRTrans := false)
  if globalLevel < .private then
    for i in imports do
      if let some mod := (← lookup (← target i) i).bind (·.mainModule?) then
        if !mod.isModule then
          throw <| IO.userError s!"cannot import non-`module` {i.module} from `module`"
  unless ← packJoin true do fastImportFail "a packed file changed since packing"
where
  target (i : Import) : FastImportM (Option UInt32) := do
    let m := packModuleFind i.module
    if m == noPackModule then return none
    return some m
  lookup (m? : Option UInt32) (i : Import) : FastImportM (Option ImportedModule) := do
    let s ← get
    let r? := match m? with
      | some m => s.byPack[m]?
      | none => s.byName[i.module]?
    return r?.map (s.records[·]!)
  goArray (imports : Array Import) (importAll isExported needsData needsIRTrans : Bool) :
      FastImportM Unit := do
    for i in imports do
      visit i (← target i) importAll isExported needsData needsIRTrans
  goPack (m : UInt32) (importAll isExported needsData needsIRTrans : Bool) : FastImportM Unit := do
    for j in 0...(packModuleNumEdges m).toNat do
      let j := j.toUInt32
      let t := packModuleEdgeTarget m j
      if t != noPackModule then
        unless ← unchanged (packModuleEdgeFlags m j) t importAll isExported needsData needsIRTrans do
          visit (packModuleEdgeImport m j) (some t) importAll isExported needsData needsIRTrans
      else
        let i := packModuleEdgeImport m j
        visit i (← target i) importAll isExported needsData needsIRTrans
  /-- Whether `visit` of an import with flags `f` (`packModuleEdgeFlags`) of the already recorded
  packed module `t` would do nothing. -/
  unchanged (f : UInt8) (t : UInt32) (importAll isExported needsData needsIRTrans : Bool) :
      FastImportM Bool := do
    let s ← get
    let some r := s.byPack[t]? | return false
    let mod := s.records[r]!
    -- as in `visit`
    let needsData := needsData && (f &&& 2 != 0 || importAll)
    let importAll := globalLevel == .private || importAll && f &&& 1 != 0
    let isExported := isExported && f &&& 2 != 0
    let needsIRTrans := needsIRTrans || (needsData && f &&& 4 != 0)
    let needsIR := needsIRTrans || importAll || globalLevel > .exported
    if !needsData && !needsIR then
      return true
    let irPhases :=
      if importAll then .all
      else if needsIRTrans then .comptime
      else .runtime
    let importAll := importAll || mod.importAll
    let isExported := isExported || mod.isExported
    let needsData := needsData || mod.hasData
    let needsIRTrans := needsIRTrans || mod.needsIRTrans
    let needsIR := needsIRTrans || importAll
    let irPhases := if irPhases == mod.irPhases then irPhases else .all
    return !(needsData && mod.parts.isEmpty) && !(needsIR && mod.irParts.isEmpty) &&
      importAll == mod.importAll && isExported == mod.isExported &&
      needsIRTrans == mod.needsIRTrans && needsData == mod.hasData && irPhases == mod.irPhases
  -- `go` of `importModulesCore`, for one import
  visit (i : Import) (m? : Option UInt32) (importAll isExported needsData needsIRTrans : Bool) :
      FastImportM Unit := do
    -- `B > none`?
    let needsData := needsData && (i.isExported || importAll)
    -- `B ≥ privateAll`?
    let importAll := globalLevel == .private || importAll && i.importAll
    -- `B ≥ public`?
    let isExported := isExported && i.isExported
    let needsIRTrans := needsIRTrans || (needsData && i.isMeta)
    let needsIR := needsIRTrans || importAll || globalLevel > .exported
    if !needsData && !needsIR then
      return
    let irPhases :=
      if importAll then .all
      else if needsIRTrans then .comptime
      else .runtime
    let goRec (mod : ImportedModule) : FastImportM Unit := do
      match m? with
      | some m =>
        -- `mod.mainModule?.isSome`, with the packed `isModule` of `mod.publicModule?`
        if mod.hasData then
          let level : OLeanLevel :=
            if packModuleIsModule m then (if mod.importAll then .private else .exported) else .exported
          if level.ctorIdx < mod.parts.size then
            -- the table holds the imports of the `.olean` parts
            goPack m (importAll := importAll) (isExported := isExported) (needsData := needsData) (needsIRTrans := needsIRTrans)
        else if let some (ir, _) := mod.irParts.back? then
          -- `mainModule?` of a module imported without data: its last IR part
          goArray (importAll := importAll) (isExported := isExported) (needsData := needsData) (needsIRTrans := needsIRTrans) ir.imports
      | none =>
        if let some data := mod.mainModule? then
          goArray (importAll := importAll) (isExported := isExported) (needsData := needsData) (needsIRTrans := needsIRTrans) data.imports
    let s ← get
    if let some r := (match m? with | some m => s.byPack[m]? | none => s.byName[i.module]?) then
      let mod := s.records[r]!
      -- when module is already imported, bump flags
      let importAll := importAll || mod.importAll
      let isExported := isExported || mod.isExported
      let needsData := needsData || mod.hasData
      let needsIRTrans := needsIRTrans || mod.needsIRTrans
      let needsIR := needsIRTrans || importAll
      let irPhases := if irPhases == mod.irPhases then irPhases else .all
      let parts ← if needsData && mod.parts.isEmpty then loadData i m? else pure mod.parts
      let irParts ← if needsIR && mod.irParts.isEmpty then loadIR i m? else pure mod.irParts
      if importAll != mod.importAll || isExported != mod.isExported ||
          needsIRTrans != mod.needsIRTrans || needsData != mod.hasData || irPhases != mod.irPhases then
        modify fun s => { s with records := s.records.set! r { mod with
          importAll, isExported, irPhases, parts, irParts, hasData := needsData, needsIRTrans }}
        -- bump entire closure
        goRec mod
      return
    -- newly discovered module
    let parts ← if needsData then loadData i m? else pure #[]
    let irParts ← if needsIR then loadIR i m? else pure #[]
    let mod : ImportedModule :=
      { i with importAll, isExported, irPhases, parts, irParts, needsIRTrans, hasData := needsData }
    goRec mod
    modify fun s =>
      let r := s.records.size
      { s with
        records := s.records.push mod
        order := s.order.push r
        byPack := if let some m := m? then s.byPack.insert m r else s.byPack
        byName := if m?.isNone then s.byName.insert i.module r else s.byName }
  reused (i : Import) (ir : Bool) : Option (Array (ModuleData × CompactedRegion)) := do
    let mod ← (← reuse).moduleNameMap[i.module]?
    let parts := if ir then mod.irParts else mod.parts
    guard !parts.isEmpty
    return parts
  noteRead (parts : Array (ModuleData × CompactedRegion)) : FastImportM (Array (ModuleData × CompactedRegion)) := do
    modify fun s => { s with read := parts.foldl (fun read part => part.2 :: read) s.read }
    return parts
  readIR (mod : Name) : FastImportM (Array (ModuleData × CompactedRegion)) := do
    if let some parts := (← get).noIR[mod]? then return parts
    let parts ← noteRead (← readIRPartsOfMod mod)
    if parts.isEmpty then modify fun s => { s with noIR := s.noIR.insert mod parts }
    return parts
  -- .olean + .olean.server (optional) + .olean.private (optional)
  loadData (i : Import) (m? : Option UInt32) : FastImportM (Array (ModuleData × CompactedRegion)) := do
    let some m := m? | do
      if let some parts := reused i false then return parts
      if let some arts := arts.find? i.module then
        noteRead (← readModuleDataParts (arts.oleanParts (inServer := globalLevel ≥ OLeanLevel.server)))
      else
        noteRead (← readModuleDataPartsOfMod i.module)
    let some readRoot? ← packModuleReadRoot m artsOf |
      fastImportFail s!"{i.module} is not read from its pack"
    let count := match artsOf[m]? with
      | some (arts, _) => (arts.oleanParts (inServer := globalLevel ≥ OLeanLevel.server)).size
      | none => if packModuleIsModule m then 3 else 1
    let some parts ← packModuleParts m false count.toUInt32 readRoot? | fastImportFail s!"{i.module} cannot be served"
    return parts
  -- .ir.sig + .ir (optional)
  loadIR (i : Import) (m? : Option UInt32) : FastImportM (Array (ModuleData × CompactedRegion)) := do
    let some m := m? | do
      if let some parts := reused i true then return parts
      if let some arts := arts.find? i.module then
        noteRead (← readModuleDataParts arts.irParts)
      else
        readIR i.module
    let some readRoot? ← packModuleReadRoot m artsOf |
      fastImportFail s!"{i.module} is not read from its pack"
    match artsOf[m]? with
    | some (arts, _) =>
      if arts.irParts.isEmpty then return (← readModuleDataParts arts.irParts)
      let some parts ← packModuleParts m true arts.irParts.size.toUInt32 readRoot? | fastImportFail s!"{i.module} cannot be served"
      return parts
    | none =>
      if packModuleHasIR m then
        let some parts ← packModuleParts m true 2 readRoot? | fastImportFail s!"{i.module} cannot be served"
        return parts
      -- not packed: read as `importModulesCore` does
      readIR i.module

/--
The module data of the imports of `env`, an object that identifies them: it is created by the import
and kept by every environment derived from it (`setMainModule` replaces the header but not this
array) (`src/paperlean/interp_cache.cpp`, `src/paperlean/native_libs.cpp`).
-/
@[export lean_paperlean_env_imports_id]
def envImportsId (env : Environment) : Array ModuleData := env.header.moduleData

/-- Whether `n` is an imported constant of `env` (`src/paperlean/interp_cache.cpp`). -/
@[export lean_paperlean_is_imported_const]
def isImportedConst (env : Environment) (n : Name) : Bool := (env.getModuleIdxFor? n).isSome

/-- The artifacts given for packed modules, if they are the packed files (literally or through a
canonical directory alias); `none` if some are not. -/
def packedArtifacts (arts : NameMap ImportArtifacts) (globalLevel : OLeanLevel) :
    IO (Option (Std.HashMap UInt32 (ImportArtifacts × Option String))) := do
  let mut artsOf : Std.HashMap UInt32 (ImportArtifacts × Option String) := {}
  let mut sameDirCache : Std.HashMap (String × String) Bool := {}
  for (n, art) in arts do
    let m := packModuleFind n
    if m == noPackModule then continue
    let (oleans, irs) := packModulePaths m
    let (packRoot, _) := packModulePackage m
    let given := art.oleanParts (inServer := globalLevel ≥ OLeanLevel.server)
    if given.size > oleans.size || art.irParts.size > irs.size then return none
    let mut readRoot? : Option String := none
    let mut sawMatch := false
    let pairs := (given.zip oleans) ++ (art.irParts.zip irs)
    for (g, o) in pairs do
      let gs := g.toString
      if gs == o then
        if sawMatch && readRoot?.isSome then return none
        sawMatch := true
      else
        let prefixStr := packRoot ++ "/"
        let some rel := o.dropPrefix? prefixStr | return none
        let suffixStr := "/" ++ rel.toString
        let some gRootSub := gs.dropSuffix? suffixStr | return none
        let gRoot := gRootSub.toString
        if gRoot.isEmpty then return none
        let key := (gRoot, packRoot)
        let same ← match sameDirCache[key]? with
          | some b => pure b
          | none =>
            let b ← samePackDirectory (System.FilePath.mk gRoot) (System.FilePath.mk packRoot)
            sameDirCache := sameDirCache.insert key b
            pure b
        unless same do return none
        if sawMatch && readRoot? != some gRoot then return none
        sawMatch := true
        readRoot? := some gRoot
    artsOf := artsOf.insert m (art, readRoot?)
  return some artsOf

/-- The modules and their names in the order of `ImportState.moduleNames`. -/
def FastImportState.result (s : FastImportState) : Array Name × Array ImportedModule :=
  let modules := s.order.map (s.records[·]!)
  (modules.map (·.module), modules)

@[noinline]
unsafe def freeCompactedRegions (regions : List CompactedRegion) : IO Unit := do
  for region in regions do
    region.free

@[noinline]
def checkFastImportDiff (s : ImportState) (legacyModules : Array ImportedModule)
    (res : Array Name × Array ImportedModule) : IO Unit := do
  let (moduleNames, modules) := res
  -- Only the modules are kept, not these arrays or the arrays of parts, so neither their
  -- identity nor their capacity matters.
  if let some d := unsafe PaperLean.graphDiff (s.moduleNames.toList, legacyModules.toList)
      (moduleNames.toList, modules.toList) false then
    throw <| IO.userError s!"PAPERLEAN_IMPORT=check: the imported modules differ from the legacy import: {d}"

@[export lean_paperlean_import_modules]
def importModulesImpl (imports : Array Import) (levelIdx : UInt8) (arts : NameMap ImportArtifacts)
    (core : Unit → IO ImportState) : IO ImportState := do
  let level : OLeanLevel := match levelIdx with | 0 => .exported | 1 => .server | _ => .private
  importTimingMark "start"
  packNextImport
  packSearchPath ((← searchPathRef.get).toArray.map (·.toString))
  let mode ← importMode
  let isExported := level < .private
  -- The modules and the regions the traversal read from files.
  let fast (reuse : Option ImportState) :
      IO (Option ((Array Name × Array ImportedModule) × List CompactedRegion)) := do
    unless ← packsLoaded do return none
    unless ← packAliasesUnambiguous do
      if ← importTimingEnabled then importTimingMark "modules.fallback (ambiguous pack root aliases)"
      return none
    let some artsOf ← packedArtifacts arts level | return none
    packBeginImport
    let ref ← IO.mkRef ({} : FastImportState)
    match ← (fastImportModules imports level arts isExported artsOf reuse ref).toBaseIO with
    | .ok _ =>
      if ← importTimingEnabled then importTimingMark s!"modules.fast packed={(← ref.get).byPack.size}"
      return some ((← ref.get).result, (← ref.get).read)
    | .error e =>
      discard <| packJoin false
      if ← importTimingEnabled then importTimingMark s!"modules.fallback ({e})"
      -- Drop all references to disk-loaded ModuleData before freeing their compacted regions.
      let read ← ref.modifyGet fun s => (s.read, {})
      unsafe freeCompactedRegions read
      return none
  let s ← do
    if mode == 1 then
      core ()
    else if mode == 2 then
      let s ← core ()
      let legacyModules := s.moduleNames.filterMap (s.moduleNameMap[·]?)
      if let some (res, read) ← fast s then
        -- Drop `res` inside `checkFastImportDiff` before freeing the regions it points into.
        try
          checkFastImportDiff s legacyModules res
        finally
          unsafe freeCompactedRegions read
      pure s
    else if let some ((moduleNames, modules), _) ← fast none then
      pure { moduleNames, moduleNameMap := modules.foldl (fun m mod => m.insert mod.module mod) {} }
    else
      core ()
  importTimingMark "modules"
  return s

end Lean
