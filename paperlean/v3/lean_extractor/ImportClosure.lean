import Lean
import Lean.PaperLean.System

/- Read compiled import metadata for a local adaptation receipt. This driver
   never elaborates the target or runs initializers from its imports. -/
open Lean System

namespace PlImportClosure

private def inputPath (key : String) : IO FilePath := do
  let some value ← IO.getEnv key | throw <| IO.userError s!"Missing {key}"
  if value.isEmpty then throw <| IO.userError s!"Empty {key}"
  return ⟨value⟩

private def identity (path : FilePath) : IO ByteArray := do
  let some id ← PaperLean.fileIdentity path.toString
    | throw <| IO.userError s!"Unreadable input {path}"
  return id

-- Lake may specify a prefix of a split module. Include its private and IR
-- edges as well, respecting any explicitly assigned paths for these parts.
private def artifactChains (setup : ModuleSetup) (nm : Name) :
    IO (Array FilePath × Array FilePath) := do
  let arts := (setup.importArts.find? nm).getD (.ofArrays #[])
  let base ← match arts.olean? with
    | some p => pure p
    | none =>
      if setup.importArts.contains nm then
        throw <| IO.userError s!"Missing setup object for {nm}"
      findOLean nm
  let server := arts.oleanServer?.getD (base.addExtension "server")
  let priv := arts.oleanPrivate?.getD (base.addExtension "private")
  let sig := arts.irSig?.getD (base.withExtension "ir.sig")
  let ir := arts.ir?.getD (base.withExtension "ir")
  let mut objects := #[base]
  if arts.oleanServer?.isSome || (← server.pathExists) then
    objects := objects.push server
  if arts.oleanPrivate?.isSome || (← priv.pathExists) then
    if objects.size != 2 then throw <| IO.userError s!"Missing server part for {nm}"
    objects := objects.push priv
  let mut code := #[]
  if arts.irSig?.isSome || arts.ir?.isSome || (← sig.pathExists) || (← ir.pathExists) then
    code := #[sig, ir]
  return (objects, code)

private def inspectImports (setup : ModuleSetup) (nm : Name) :
    IO (Array Name × Array FilePath) := do
  let (objects, code) ← artifactChains setup nm
  let files := objects ++ code
  let before ← files.mapM identity
  -- Each chain shares a base mapping. Keep the mappings until this short-lived
  -- driver exits because imported names can point into their compacted regions.
  let data ← readModuleDataParts objects
  let some (main, _) := data[0]? | throw <| IO.userError s!"No module data for {nm}"
  if main.isModule && (objects.size != 3 || code.isEmpty) then
    throw <| IO.userError s!"Incomplete split artifacts for {nm}"
  let irData ← readModuleDataParts code
  let mut deps := #[]
  let mut seen : Std.HashSet Name := {}
  for (part, _) in data ++ irData do
    for imp in part.imports do
      unless seen.contains imp.module do
        seen := seen.insert imp.module
        deps := deps.push imp.module
  if (← files.mapM identity) != before || (← artifactChains setup nm) != (objects, code) then
    throw <| IO.userError s!"Artifacts changed while reading {nm}"
  return (deps, files)

private def graph (source setupFile : FilePath) : IO Json := do
  let before ← #[source, setupFile].mapM identity
  let setup ← ModuleSetup.load setupFile
  let text ← IO.FS.readFile source
  let header ← Lean.parseImports' text source.toString
  let (parsed, _, messages) ← Elab.parseImports text (some source.toString)
  if text.startsWith "#lang" || messages.hasErrors || parsed != header.imports then
    throw <| IO.userError "Unresolved module header"
  let roots := (header.imports ++ setup.imports?.getD #[]).map (·.module)
  let mut pending := roots
  let mut modules : NameMap Json := {}
  while !pending.isEmpty do
    let nm := pending.back!
    pending := pending.pop
    if modules.contains nm then continue
    let (deps, files) ← inspectImports setup nm
    modules := modules.insert nm <| Json.mkObj [
      ("imports", toJson deps), ("files", toJson files)]
    pending := pending ++ deps
  if (← #[source, setupFile].mapM identity) != before then
    throw <| IO.userError "Source or setup changed during import resolution"
  return Json.mkObj [
    ("imports", toJson roots), ("setup", toJson setup), ("modules", toJson modules)]

def run (args : List String) : IO UInt32 := do
  let (setup, source, out) ← match args with
    | [setup, source, out] => pure (FilePath.mk setup, FilePath.mk source, FilePath.mk out)
    | [] => pure (← inputPath "PL_ADAPTER_SETUP", ← inputPath "PL_ADAPTER_SOURCE",
        ← inputPath "PL_ADAPTER_IR")
    | _ =>
      IO.println "Usage: pl-import-closure <setup.json> <source.lean> <out.json>"
      return if args == ["--help"] then 0 else 2
  let root ← match ← IO.getEnv "LEAN_SYSROOT" with
    | some root => pure (FilePath.mk root)
    | none => getBuildDir
  initSearchPath root
  let result ← graph source setup
  IO.FS.writeFile out result.compress
  return 0

end PlImportClosure

def main := PlImportClosure.run
