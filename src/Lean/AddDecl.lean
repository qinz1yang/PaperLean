/-
Copyright (c) 2024 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Meta.Sorry
public import Lean.Util.CollectAxioms
public import Lean.OriginalConstKind
public import Lean.AutoDecl
import Lean.Linter.Init
import Lean.Compiler.MetaAttr
import Lean.Util.RecDepth
import all Lean.OriginalConstKind  -- for accessing `privateConstKindsExt`
import Lean.PaperLean.ProofInputs

public section

namespace Lean

/-- Adds given declaration to the environment, respecting `debug.skipKernelTC`. -/
def Kernel.Environment.addDecl (env : Environment) (opts : Options) (decl : Declaration)
    (cancelTk? : Option IO.CancelToken := none) : Except Exception Environment :=
  if debug.skipKernelTC.get opts then
    addDeclWithoutChecking env decl
  else
    addDeclCore env (Core.getMaxHeartbeats opts).toUSize (maxRecDepth.get opts).toUSize decl cancelTk?

private def Environment.addDeclAux (env : Environment) (opts : Options) (decl : Declaration)
    (cancelTk? : Option IO.CancelToken := none) : Except Kernel.Exception Environment :=
  env.addDeclCore (Core.getMaxHeartbeats opts).toUSize (maxRecDepth.get opts).toUSize decl cancelTk?
    (!debug.skipKernelTC.get opts)

open Linter in
/--
Saves the state of `Lean.Option`s associated with environment linters into `envLinterSnapshotExt`
-/
def snapshotEnvLinterOptions (declName : Name) : CoreM Unit := do
  let envLinterOpts ← envLinterOptionsRef.get
  unless envLinterOpts.isEmpty do
    let linterOptions ← getLinterOptions
    unless ← isAutoDeclOrPrivate_Internal declName do
      let mut snapshot : NameMap Bool := {}
      for opt in envLinterOpts do
        snapshot := snapshot.insert opt.name (getLinterValue opt linterOptions)
      modifyEnv (envLinterSnapshotExt.insert · declName snapshot)

private def isNamespaceName : Name → Bool
  | .str .anonymous _ => true
  | .str p _          => isNamespaceName p
  | _                 => false

private def registerNamePrefixes (env : Environment) (name : Name) : Environment :=
  -- namespaces are based on the un-encoded name (`isNamespaceName` is false for any private name)
  let name := privateToUserName name
  match name with
    | .str _ s =>
      if s.front == '_' then
        -- Do not register namespaces that only contain internal declarations.
        env
      else
        go env name
    | _ => env
where go env
  | .str p _ => if isNamespaceName p then go (env.registerNamespace p) p else env
  | _        => env

/-- If `warn.sorry` is set to true, then, so long as the message log does not already have any errors,
declarations with `sorryAx` generate the "declaration uses `sorry`" warning. -/
register_builtin_option warn.sorry : Bool := {
  defValue := true
  descr    := "warn about uses of `sorry` in declarations added to the environment"
}

/--
If the `warn.sorry` option is set to true and there are no errors in the log already,
logs a warning if the declaration uses `sorry`.
-/
def warnIfUsesSorry (decl : Declaration) : CoreM Unit := do
  if warn.sorry.get (← getOptions) then
    if !(← MonadLog.hasErrors) && decl.hasSorry then
      -- Find an actual sorry expression to use for `sorry`.
      -- That way the user can hover over it to see its type and use "go to definition" if it is a labeled sorry.
      let findSorry : StateRefT (Array (Bool × MessageData)) MetaM Unit := decl.forEachSorryM fun s => do
        let s' ← addMessageContext s
        modify fun arr => arr.push (s.isSyntheticSorry, s')
      let (_, sorries) ← findSorry |>.run #[] |>.run'
      -- Prefer reporting a synthetic sorry.
      -- These can appear without logged errors if `decl` is referring to declarations with elaboration errors;
      -- that's where a user should direct their focus.
      if let some (_, s) := sorries.find? (·.1) <|> sorries[0]? then
        logWarning <| .tagged `hasSorry m!"declaration uses `{s}`"
      else
        -- This case should not happen, but it ensures a warning will get logged no matter what.
        logWarning <| .tagged `hasSorry m!"declaration uses `sorry`"

builtin_initialize
  registerTraceClass `addDecl

/--
Records that `declName` is about to be added as a declaration of kind `kind` that is exported as a
different kind; see `getOriginalConstKind?`. `addDecl` does this by itself, so this function is
needed only where `addDecl` is run on a different environment branch, in order to make the
information available on the current branch early.
-/
def recordOriginalConstKind (env : Environment) (declName : Name) (kind : ConstantKind) :
    Environment :=
  privateConstKindsExt.insert env declName kind

set_option compiler.ignoreBorrowAnnotation true in
@[extern "lean_paperlean_add_decl_core"]
private opaque addDeclCorePaperLeanOwned (decl : Declaration) (forceExpose : Bool) : CoreM Unit

@[noinline] private def addDeclCorePaperLean (decl : Declaration) (forceExpose : Bool)
    (ctx : @& Core.Context) (s : @& IO.Ref Core.State) : EIO Exception Unit :=
  addDeclCorePaperLeanOwned decl forceExpose ctx s

private def addDeclCore (decl : Declaration) (forceExpose : Bool) : CoreM Unit :=
  (PaperLean.nativePath decl).select (addDeclCorePaperLean decl forceExpose) do
  withTraceNode `addDecl (fun _ => return m!"adding declarations {decl.getNames}") do
  -- register namespaces for newly added constants; this used to be done by the kernel itself
  -- but that is incompatible with moving it to a separate task
  -- NOTE: we do not use `getTopLevelNames` here so that inductive types are registered as
  -- namespaces
  modifyEnv (decl.getNames.foldl registerNamePrefixes)

  -- convert `Declaration` to `ConstantInfo` to use as a preliminary value in the environment until
  -- kernel checking has finished; not all cases are supported yet
  let mut exportedInfo? := none
  let (name, info, kind) ← match decl with
    | .thmDecl thm =>
      if !forceExpose && (← getEnv).header.isModule then
        trace[addDecl] "exporting theorem {thm.name} as axiom"
        exportedInfo? := some <| .axiomInfo { thm with isUnsafe := false }
      pure (thm.name, .thmInfo thm, .thm)
    | .defnDecl defn | .mutualDefnDecl [defn] =>
      if !forceExpose && (← getEnv).header.isModule && !(← getEnv).isExporting then
        trace[addDecl] "exporting definition {defn.name} as axiom"
        exportedInfo? := some <| .axiomInfo { defn with isUnsafe := defn.safety != .safe }
      pure (defn.name, .defnInfo defn, .defn)
    | .opaqueDecl op =>
      if !forceExpose && (← getEnv).header.isModule && !(← getEnv).isExporting then
        trace[addDecl] "exporting opaque {op.name} as axiom"
        exportedInfo? := some <| .axiomInfo { op with }
      pure (op.name, .opaqueInfo op, .opaque)
    | .axiomDecl ax => pure (ax.name, .axiomInfo ax, .axiom)
    | _ =>
      trace[addDecl] "no matching async adding rules, adding synchronously"
      return (← doAdd)

  -- Check early so we can avoid related env ext panics that would happen before the check in the
  -- kernel.
  if (← getEnv).containsOnBranch name then
    throwKernelException <| .alreadyDeclared (← getEnv).toKernelEnv name

  if decl.getTopLevelNames.all isPrivateName then
    if (← ResolveName.backward.privateInPublic.getM) then
      trace[addDecl] "private decl under `privateInPublic`, exporting as is"
      exportedInfo? := some info
    else
      trace[addDecl] "not exporting private declaration at all"
      exportedInfo? := none
  else
    -- preserve original constant kind in extension if different from exported one
    if exportedInfo?.isSome then
      -- may already have been done by `recordOriginalConstKind`
      if (privateConstKindsExt.find? (asyncMode := .local) (← getEnv) name).isNone then
        modifyEnv (privateConstKindsExt.insert · name kind)
    else
      trace[addDecl] "no matching exporting rules, exporting as is"
      exportedInfo? := some info

  let env ← getEnv
  -- no environment extension changes to report after kernel checking; ensures we do not
  -- accidentally wait for this snapshot when querying extension states
  let async ← env.addConstAsync (reportExts := false) name kind
    (exportedKind? := exportedInfo?.map (.ofConstantInfo))
  -- report preliminary constant info immediately
  async.commitConst async.asyncEnv (some info) (exportedInfo? <|> info)
  setEnv async.mainEnv

  let doAddAndCommit := do
    setEnv async.asyncEnv
    try
      doAdd
    finally
      async.commitCheckEnv (← getEnv)

  if Elab.async.get (← getOptions) then
    let cancelTk ← IO.CancelToken.new
    let checkAct ← Core.wrapAsyncAsSnapshot (cancelTk? := cancelTk) fun _ => doAddAndCommit
    let t ← BaseIO.mapTask checkAct env.checked
    -- Do not display reporting range; most uses of `addDecl` are for registering auxiliary decls
    -- users should not worry about and other callers can add a separate task with ranges
    -- themselves, see `MutualDef`.
    Core.logSnapshotTask { stx? := none, reportingRange := .skip, task := t, cancelTk? := cancelTk }
  else
    try
      doAddAndCommit
    finally
      setEnv async.mainEnv
where
  doAdd := do
    profileitM Exception "type checking" (← getOptions) do
      withTraceNode `Kernel (fun _ => return m!"typechecking declarations {decl.getTopLevelNames}") do
        warnIfUsesSorry decl
        try
          let env ← (← getEnv).addDeclAux (← getOptions) decl (← read).cancelTk?
            |> ofExceptKernelException
          setEnv env
        catch ex =>
          -- avoid follow-up errors by (trying to) add broken decl as axiom
          addAsAxiom
          throw ex
  addAsAxiom := do
    -- try to add as axiom with given type for def/theorem
    match decl with
    | .defnDecl d | .thmDecl d =>
      let fallbackDecl := .axiomDecl {
        name := d.name, levelParams := d.levelParams, type := d.type, isUnsafe := false
      }
      try
        let env ← (← getEnv).addDeclAux (← getOptions) fallbackDecl (← read).cancelTk?
          |> ofExceptKernelException
        setEnv env
        return
      catch _ => pure ()
    | _ => pure ()

    -- otherwise, add as axiom with type `sorry`
    for n in decl.getNames do
      let fallbackDecl := .axiomDecl {
        name := n, levelParams := []
        type := mkApp2 (mkConst ``sorryAx [1]) (mkSort 0) (mkConst ``true), isUnsafe := false
      }
      try
        let env ← (← getEnv).addDeclAux (← getOptions) fallbackDecl (← read).cancelTk?
          |> ofExceptKernelException
        setEnv env
        return
      catch _ => pure ()

/--
Adds the given declaration to the environment's private scope, deriving a suitable presentation in
the public scope if under the module system and if the declaration is not private. If `forceExpose`
is true, exposes the declaration body, i.e. preserves the full representation in the public scope,
independently of `Environment.isExporting` and even for theorems.
-/
def addDecl (decl : Declaration) (forceExpose := false) : CoreM Unit := do
  addDeclCore decl forceExpose
  discard <| decl.getTopLevelNames.mapM snapshotEnvLinterOptions

def addAndCompile (decl : Declaration) (logCompileErrors : Bool := true)
    (markMeta : Bool := false) : CoreM Unit := do
  addDecl decl
  if markMeta then
    for n in decl.getNames do
      modifyEnv (Lean.markMeta · n)
  compileDecl decl (logErrors := logCompileErrors)

/-!
PaperLean (research prototype, kernel-check scheduling): today every declaration's kernel check waits for
every earlier declaration's check (`BaseIO.mapTask _ env.checked`). With `PAPERLEAN_EARLY_KCHECK=N` (N > 0),
a declaration that would queue behind an unresolved `env.checked` is also checked at once, in its own task
(at most N at a time per process), against the latest checked environment of the module plus the not yet
checked constants it may consult (`Environment.earlyCheckEnv?`). The serial task then commits the declaration
without checking if that verdict is valid for its checked environment (`Environment.commitEarlyCheck?`), and
otherwise runs today's code. `PAPERLEAN_EARLY_KCHECK` unset or 0: today's code path only.
-/
namespace PaperLean.KernelSchedule

@[extern "lean_paperlean_is_batch_compile"]
private opaque batchCompileModeNative : BaseIO Bool

/-- Post-fork cached config: `(maxEarly, delayMs, logFile?)`. Loaded lazily on first use (never
during server pre-fork init) so forked children honor their own argv and environment. Defaults to
`maxEarly = 4, delayMs = 5` for batch compiles (`lean Foo.lean`) and `0` for `--server`/`--worker`/`--run`. -/
builtin_initialize configRef : IO.Ref (Option (Nat × Nat × Option String)) ← IO.mkRef none

def getConfig : BaseIO (Nat × Nat × Option String) := do
  if let some cfg := ← configRef.get then
    return cfg
  let batch ← if PaperLean.nativeAvailable configRef then batchCompileModeNative else pure false
  let maxEarly ← match ← IO.getEnv "PAPERLEAN_EARLY_KCHECK" with
    | some s => pure (s.toNat?.getD 0)
    | none => pure (if batch then 4 else 0)
  let delayMs ← match ← IO.getEnv "PAPERLEAN_EARLY_KCHECK_DELAY_MS" with
    | some s => pure (s.toNat?.getD 5)
    | none => pure 5
  let logFile? ← IO.getEnv "PAPERLEAN_EARLY_KCHECK_LOG"
  let cfg := (maxEarly, delayMs, logFile?)
  configRef.set (some cfg)
  return cfg

/-- Number of early checks running, and the gates of those waiting for a slot (FIFO). -/
builtin_initialize slotsRef : IO.Ref (Nat × Array (IO.Promise Unit)) ← IO.mkRef (0, #[])

/-- A task that resolves when the caller may run (at most `maxEarly` at a time); `release` afterwards. -/
def acquire (maxEarly : Nat) : BaseIO (Task Unit) := do
  let gate ← IO.Promise.new
  let admitted ← slotsRef.modifyGet fun (n, waiting) =>
    if n < maxEarly then (true, (n + 1, waiting)) else (false, (n, waiting.push gate))
  if admitted then
    return .pure ()
  else
    return gate.result?.map (sync := true) fun _ => ()

def release : BaseIO Unit := do
  let next? ← slotsRef.modifyGet fun (n, waiting) =>
    if h : 0 < waiting.size then (some waiting[0], (n, waiting.eraseIdx 0)) else (none, (n - 1, waiting))
  if let some next := next? then
    next.resolve ()

/-- `IO.monoMsNow` when a serial check task last started (chain progress). -/
builtin_initialize progressRef : IO.Ref Nat ← IO.mkRef 0

/-- The latest checked kernel environment seen, with its main module. -/
builtin_initialize latestRef : IO.Ref (Option (Name × Kernel.Environment)) ← IO.mkRef none

def noteChecked (mod : Name) (kenv : Kernel.Environment) : BaseIO Unit :=
  latestRef.set (some (mod, kenv))

def logEvent (logFile? : Option String) (ev : String) (decl : Declaration) : BaseIO Unit := do
  if let some f := logFile? then
    let line := s!"{ev} {decl.getTopLevelNames}\n"
    discard <| (IO.FS.withFile f .append fun h => h.putStr line).toBaseIO

end PaperLean.KernelSchedule

/--
PaperLean: starts an early kernel check of `decl` if enabled and the serial chain is
backlogged (`env.checked` unresolved). The calling thread's heartbeat count is left unchanged.
The early check's task starts with a fresh kernel heartbeat count and calls the kernel exactly as
`Environment.addDeclCore` does (same limits, same cancellation token).
-/
private def startEarlyCheck? (env : Environment) (decl : Declaration) (opts : Options)
    (cancelTk : IO.CancelToken) :
    BaseIO (Option (IO.Ref Bool × Task (Option Environment.EarlyCheck))) := do
  if debug.skipKernelTC.get opts || diagnostics.get opts || profiler.get opts ||
      trace.profiler.get opts then
    return none
  let hb ← IO.getNumHeartbeats
  let (cap, delayMs, logFile?) ← PaperLean.KernelSchedule.getConfig
  if cap == 0 then
    IO.setNumHeartbeats hb
    return none
  let mod := env.mainModule
  let res ← if ← IO.hasFinished env.checked then
      PaperLean.KernelSchedule.noteChecked mod env.checked.get
      pure none
    else
      let maxHb := (Core.getMaxHeartbeats opts).toUSize
      let maxRd := (maxRecDepth.get opts).toUSize
      -- claimed by whichever of the early task and the serial task starts first
      let claimed ← IO.mkRef false
      let gate ← PaperLean.KernelSchedule.acquire cap
      let t ← BaseIO.bindTask (sync := true) gate fun _ => BaseIO.asTask (prio := .default) do
        -- wait until the serial chain has been stuck for `delayMs` (it may reach this declaration first)
        if delayMs > 0 then
          let stuck := (← IO.monoMsNow) - (← PaperLean.KernelSchedule.progressRef.get)
          if stuck < delayMs then
            IO.sleep (delayMs - stuck).toUInt32
        let r ← if ← claimed.modifyGet fun c => (!c, true) then
            -- the latest checked environment at the time the check starts
            let r? := match ← PaperLean.KernelSchedule.latestRef.get with
              | some (m, k) => if m == mod then some k else none
              | none => none
            match env.earlyCheckEnv? r? decl with
            | none => PaperLean.KernelSchedule.logEvent logFile? "early-noenv" decl; pure none
            | some ec =>
              match Kernel.Environment.addDeclCore ec.env maxHb maxRd decl (some cancelTk) with
              | .ok _ =>
                PaperLean.KernelSchedule.logEvent logFile?
                  s!"early-accepted delta={ec.delta.size} borrowed={ec.borrowed.size}" decl
                pure (some ec)
              | .error _ => PaperLean.KernelSchedule.logEvent logFile? "early-rejected" decl; pure none
          else
            PaperLean.KernelSchedule.logEvent logFile? "early-skipped" decl
            pure none
        PaperLean.KernelSchedule.release
        return r
      pure (some (claimed, t))
  IO.setNumHeartbeats hb
  return res

set_option compiler.ignoreBorrowAnnotation true in
@[export lean_paperlean_add_decl_core]
private def addDeclCorePaperLeanImpl (decl : Declaration) (forceExpose : Bool) : CoreM Unit :=
  withTraceNode `addDecl (fun _ => return m!"adding declarations {decl.getNames}") do
  modifyEnv (decl.getNames.foldl registerNamePrefixes)

  let mut exportedInfo? := none
  let (name, info, kind) ← match decl with
    | .thmDecl thm =>
      if !forceExpose && (← getEnv).header.isModule then
        trace[addDecl] "exporting theorem {thm.name} as axiom"
        exportedInfo? := some <| .axiomInfo { thm with isUnsafe := false }
      pure (thm.name, .thmInfo thm, .thm)
    | .defnDecl defn | .mutualDefnDecl [defn] =>
      if !forceExpose && (← getEnv).header.isModule && !(← getEnv).isExporting then
        trace[addDecl] "exporting definition {defn.name} as axiom"
        exportedInfo? := some <| .axiomInfo { defn with isUnsafe := defn.safety != .safe }
      pure (defn.name, .defnInfo defn, .defn)
    | .opaqueDecl op =>
      if !forceExpose && (← getEnv).header.isModule && !(← getEnv).isExporting then
        trace[addDecl] "exporting opaque {op.name} as axiom"
        exportedInfo? := some <| .axiomInfo { op with }
      pure (op.name, .opaqueInfo op, .opaque)
    | .axiomDecl ax => pure (ax.name, .axiomInfo ax, .axiom)
    | _ =>
      trace[addDecl] "no matching async adding rules, adding synchronously"
      return (← doAdd)

  if (← getEnv).containsOnBranch name then
    throwKernelException <| .alreadyDeclared (← getEnv).toKernelEnv name

  if decl.getTopLevelNames.all isPrivateName then
    if (← ResolveName.backward.privateInPublic.getM) then
      trace[addDecl] "private decl under `privateInPublic`, exporting as is"
      exportedInfo? := some info
    else
      trace[addDecl] "not exporting private declaration at all"
      exportedInfo? := none
  else
    if exportedInfo?.isSome then
      if (privateConstKindsExt.find? (asyncMode := .local) (← getEnv) name).isNone then
        modifyEnv (privateConstKindsExt.insert · name kind)
    else
      trace[addDecl] "no matching exporting rules, exporting as is"
      exportedInfo? := some info

  let env ← getEnv
  let async ← env.addConstAsync (reportExts := false) name kind
    (exportedKind? := exportedInfo?.map (.ofConstantInfo))
  async.commitConst async.asyncEnv (some info) (exportedInfo? <|> info)
  let mainEnv ← PaperLean.ProofInputs.record async.mainEnv decl (← getOptions)
    (exportedInfo?.any (fun i => i matches .defnInfo _))
  setEnv mainEnv

  let doAddAndCommit (early? : Option (IO.Ref Bool × Task (Option Environment.EarlyCheck))) := do
    -- PaperLean: chain progress, for the delay of early checks (counting no heartbeats)
    let hb0 ← IO.getNumHeartbeats
    let (cap, _, _) ← PaperLean.KernelSchedule.getConfig
    if cap > 0 then
      PaperLean.KernelSchedule.progressRef.set (← IO.monoMsNow)
    IO.setNumHeartbeats hb0
    setEnv async.asyncEnv
    try
      doAdd early?
    finally
      async.commitCheckEnv (← getEnv)
      -- PaperLean: the latest checked environment, for later early checks
      if early?.isSome then
        PaperLean.KernelSchedule.noteChecked env.mainModule (← getEnv).checked.get

  if Elab.async.get (← getOptions) then
    let cancelTk ← IO.CancelToken.new
    let early? ← startEarlyCheck? env decl (← getOptions) cancelTk
    let checkAct ← Core.wrapAsyncAsSnapshot (cancelTk? := cancelTk) fun _ => doAddAndCommit early?
    let t ← BaseIO.mapTask checkAct env.checked
    Core.logSnapshotTask { stx? := none, reportingRange := .skip, task := t, cancelTk? := cancelTk }
  else
    try
      doAddAndCommit none
    finally
      setEnv mainEnv
where
  doAdd (early? : Option (IO.Ref Bool × Task (Option Environment.EarlyCheck)) := none) := do
    profileitM Exception "type checking" (← getOptions) do
      withTraceNode `Kernel (fun _ => return m!"typechecking declarations {decl.getTopLevelNames}") do
        warnIfUsesSorry decl
        -- PaperLean: an early check's verdict, if it accepted and holds here; otherwise today's check
        if let some (claimed, early) := early? then
          let hb ← IO.getNumHeartbeats
          let curEnv ← getEnv
          -- an early check that has not started yet never will: then check here, as today
          let notStarted ← claimed.modifyGet fun c => (!c, true)
          let env? ← if notStarted then pure none else
            match ← IO.wait early with
            | some ec => pure (curEnv.commitEarlyCheck? decl ec)
            | none => pure none
          let (_, _, logFile?) ← PaperLean.KernelSchedule.getConfig
          PaperLean.KernelSchedule.logEvent logFile? (if notStarted then "serial-notstarted" else
            if env?.isSome then "commit-early" else "serial-fallback") decl
          IO.setNumHeartbeats hb
          if let some env := env? then
            setEnv env
            return
        try
          let env ← (← getEnv).addDeclAux (← getOptions) decl (← read).cancelTk?
            |> ofExceptKernelException
          setEnv env
        catch ex =>
          addAsAxiom
          throw ex
  addAsAxiom := do
    match decl with
    | .defnDecl d | .thmDecl d =>
      let fallbackDecl := .axiomDecl {
        name := d.name, levelParams := d.levelParams, type := d.type, isUnsafe := false
      }
      try
        let env ← (← getEnv).addDeclAux (← getOptions) fallbackDecl (← read).cancelTk?
          |> ofExceptKernelException
        setEnv env
        return
      catch _ => pure ()
    | _ => pure ()

    for n in decl.getNames do
      let fallbackDecl := .axiomDecl {
        name := n, levelParams := []
        type := mkApp2 (mkConst ``sorryAx [1]) (mkSort 0) (mkConst ``true), isUnsafe := false
      }
      try
        let env ← (← getEnv).addDeclAux (← getOptions) fallbackDecl (← read).cancelTk?
          |> ofExceptKernelException
        setEnv env
        return
      catch _ => pure ()

end Lean
