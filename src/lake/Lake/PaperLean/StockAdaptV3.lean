/-
Copyright (c) 2026 PaperLean contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

prelude
import Init
public import Lake.Config.Workspace
public import Lake.Config.Module
import Lake.Config.LeanExe
import Lake.PaperLean.Heartbeats
import Lake.PaperLean.Native
import Lean.Data.Json.Parser
import Lean.Data.Json.Printer
import Lean.Setup

open System Lean

namespace Lake.PaperLean.StockAdaptV3

/-- Use the driver installed alongside this Lake. Ignore user Python settings and
avoid writing bytecode into the installed toolchain. -/
private def driver (args : List String) : IO IO.Process.SpawnArgs := do
  let some root := (← IO.appDir).parent | throw <| IO.userError "cannot locate PaperLean"
  let script := root / "lib" / "paperlean-v3" / "paperlean_v3_builtin.py"
  unless ← script.pathExists do
    throw <| IO.userError s!"missing PaperLean stock-adapt-v3 driver at {script}"
  return {cmd := "python3", args := #["-E", "-s", "-B", script.toString] ++ args.toArray}

/-- The standalone command needs no workspace. Pass the caller's stdin through
unchanged, including when the request is a snapshot provided by an RPC worker. -/
public def run (args : List String) : IO UInt32 := do
  let child ← IO.Process.spawn (← driver args)
  child.wait

/-- Reuse the compiler's setup, expanding compact import paths and setup indexes
to Stock's JSON representation. Cache restores may leave no setup or an expired
index. In that case Lean resolves imports on the workspace's search path. -/
private def moduleSetup (mod : Module) : IO ModuleSetup := do
  let side := mod.irPath "setup.paperlean"
  let mut setup : ModuleSetup := {name := mod.name, package? := mod.pkg.id?}
  if ← side.pathExists then
    let json ← IO.ofExcept <| Json.parse (← IO.FS.readFile side)
    let compact ← IO.ofExcept <| Lean.PaperLean.setupFromJsonCompact? json
    if let some ref := compact.importArts.find? .anonymous then
      let some index := ref.toArrays[0]?.bind (·[0]?)
        | throw <| IO.userError s!"malformed setup index for {mod.name}"
      -- Lake removes temporary setup generations at build exit. A damaged
      -- index that still exists must instead fail the request.
      if ← index.pathExists then
        setup ← IO.ofExcept (← Lean.PaperLean.withSetupIndex compact)
      else
        setup := {compact with importArts := compact.importArts.erase .anonymous}
    else
      setup := compact
  else if ← mod.setupFile.pathExists then
    setup ← ModuleSetup.load mod.setupFile
  else if !mod.dynlibs.isEmpty || !mod.plugins.isEmpty then
    throw <| IO.userError s!"missing plugin setup for {mod.name}"
  unless setup.name == mod.name do
    throw <| IO.userError s!"setup for {setup.name} does not match {mod.name}"
  -- Re-read direct imports from the source and take options from the loaded workspace.
  return {setup with imports? := none, options := mod.leanOptions}

/-- Construct the same request used by the Python API from a completed build.
The driver is responsible for hashing the source and resolving the Stock closure. -/
public def moduleRequest (ws : Workspace) (mod : Module) : IO Json := do
  let setup ← moduleSetup mod
  let record ← Heartbeats.advisoryRecord ws.dir mod
  return Json.mkObj [
    ("project_root", toJson ws.dir),
    ("module", toJson mod.name.toString),
    ("source", toJson mod.leanFile),
    ("olean", toJson mod.oleanFile),
    ("setup", toJson setup),
    ("lean_path", toJson ws.leanPath),
    ("weak_lean_args", toJson mod.weakLeanArgs),
    ("lean_args", toJson mod.leanArgs),
    ("heartbeats", toJson record)
  ]

/-- Submit a frozen build generation in one call. The driver verifies modules
concurrently. Check the entire ordered batch before exposing any proposals. -/
private def checkBatch (ws : Workspace) (mods : Array Module) (mode : String) : IO (Array Json) := do
  let requests ← mods.mapM (moduleRequest ws)
  let request := Json.mkObj [
    ("modules", Json.arr requests),
    ("check_nanoda", toJson (mode != "off")),
    ("nanoda_mode", toJson mode)
  ]
  let proc ← driver ["--request", "-"]
  let out ← IO.Process.output {proc with cwd := some ws.dir} (some request.compress)
  unless out.stderr.isEmpty do IO.eprint out.stderr
  let reply ← IO.ofExcept <| Json.parse out.stdout
  let results ← IO.ofExcept <| reply.getObjValAs? (Array Json) "results"
  unless results.size == mods.size do
    throw <| IO.userError s!"expected {mods.size} adapter results, got {results.size}"
  let mut passed := true
  let mut rows := #[]
  for mod in mods, result in results do
    let status ← IO.ofExcept <| result.getObjValAs? String "status"
    let verified ← IO.ofExcept <| result.getObjValAs? Bool "stock_verified"
    let name? := (result.getObjValAs? String "module").toOption
    -- Validation can fail before the adapter resolves the module name.
    if (verified || name?.isSome) && name? != some mod.name.toString then
      throw <| IO.userError s!"mismatched adapter response for {mod.name}"
    if verified != (status == "native_pass" || status == "adapted_pass") then
      throw <| IO.userError s!"inconsistent Stock response for {mod.name}"
    if verified && mode == "auto_repair" && result.getObjValD "nanoda_verified" != Json.bool true then
      throw <| IO.userError s!"missing nanoda verification for {mod.name}"
    passed := passed && verified
    rows := rows.push (result.setObjVal! "module" (toJson mod.name.toString))
  let verified ← IO.ofExcept <| reply.getObjValAs? Bool "stock_verified"
  if verified != passed || out.exitCode != (if passed then 0 else 1) then
    throw <| IO.userError s!"inconsistent adapter batch verdict (exit {out.exitCode})"
  return rows

/-- Verify one immutable input. Source publication belongs to the build owner. -/
public def checkModule (ws : Workspace) (mod : Module) (mode : String := "off") : IO Json := do
  return (← checkBatch ws #[mod] mode)[0]!

/-- Check all built modules of the root package in deterministic order, including
executable roots. A dependency package is never a repair target. -/
public def checkWorkspace (ws : Workspace) (mode : String := "off") : IO UInt32 := do
  let mut mods ← builtModules ws.root
  for exe in ws.root.leanExes do
    if !mods.contains exe.root && (← exe.root.oleanFile.pathExists) then
      mods := mods.push exe.root
  if mods.isEmpty then
    IO.eprintln "paperlean: --stock-adapt-v3 found no built root-package modules"
    return 1
  mods := mods.qsort (fun a b => a.name.toString < b.name.toString)
  -- Bound memory for expanded import tables and base64 proposals on large projects.
  let batchSize := 32
  let mut passed := true
  try
    for start in [0:mods.size:batchSize] do
      let results ← checkBatch ws (mods.extract start (start + batchSize)) mode
      for result in results do
        IO.println result.compress
        unless ← IO.ofExcept (result.getObjValAs? Bool "stock_verified") do
          passed := false
    return if passed then 0 else 1
  catch e =>
    IO.eprintln s!"paperlean: {e}"
    return 1

end Lake.PaperLean.StockAdaptV3
