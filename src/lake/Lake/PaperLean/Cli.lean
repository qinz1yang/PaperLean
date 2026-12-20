/-
Copyright (c) 2026 PaperLean contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

prelude
import Init
public import Lake.Load.Config
public import Lake.Config.Workspace
import Lake.Load.Workspace
import Lake.Config.LeanExe
import Lake.PaperLean.Env
import Lake.PaperLean.Cache
import Lake.PaperLean.Prepare
import Lake.PaperLean.Update
import Lake.PaperLean.BuildData
import Lake.PaperLean.HashCache
import Lake.PaperLean.ReuseSummary
import Lake.PaperLean.Heartbeats
import Lake.PaperLean.StockAdaptV3
import Lean.PaperLean.System
import Lean.PaperLean.OLeanPack
import Lean.PaperLean.NativeLibs
import Lean.Data.Json.Printer
import Lake.PaperLean.MidBuild
import Lake.PaperLean.Server

/-!
The `paperlean` command (`lake paperlean`, run by the toolchain's `bin/paperlean`, which the front end
in elan's `bin` runs for the Lean version of a project: `frontEnd`). A project keeps official Lean as
its toolchain, which `lake build` and the editor use; `paperlean build` and the other commands run
this toolchain's Lake with prepared data and packing (`runLake`), `paperlean build` in this process
where it can (`runBuild`).
-/

open System Lean

namespace Lake.PaperLean

def usage : String := "usage: paperlean <command> [arguments]

commands:
  prepare [--all] [-j N] [--no-native] [names]
                            prepare packs, the import image and native libraries of the dependencies:
                            of all of them, or of the named packages (or packages of the named
                            libraries) with the packages they depend on that are not prepared yet,
                            keeping the others' data; with --all, or if it is named, also a pack of
                            the root package. The packs and libraries are kept in a cache that all
                            workspaces share, and made again only for packages whose files changed
  build [--rebuild-deps] [--prepare[=names]] [--serve] [--official-heartbeats[=report|recheck|rebuild|exact]]
        [--official-heartbeats-report FILE] [--stock-adapt-v3 [--check-nanoda] [--nanoda-mode MODE]]
        [lake arguments]
                            check the dependencies, report whether prepared data is used, then run
                            `lake build`; with --prepare, pack the root package's modules that
                            changed afterwards (named dependencies are prepared again in full);
                            with --serve (or PAPERLEAN_LEAN_SERVE=1, off by default), serve compiles
                            from opt-in fork servers; with --official-heartbeats, flag declarations
                            near maxHeartbeats and re-check flagged modules with official Lean.
                            --stock-adapt-v3 checks all built root-package modules with Stock Lean
                            and emits one JSON result per module in name order.
                            --check-nanoda enables parallel kernel replay and automatic repair.
                            --nanoda-mode accepts auto_repair, report_only, or off (Stock only)
  stock-adapt-v3 [options]  check a source snapshot or a batch and return the result as JSON.
                            Use --request - to read a request from stdin or --help for options.
                            Source write-back belongs to the caller in both modes
  cache get [arguments]     download built dependencies, then prepare them
  update [names]            update the dependencies if a PaperLean for the Lean version they then
                            need is available, then prepare them; nothing changes otherwise
  status [--verify]         show the prepared data and whether Lean uses it; with --verify, also
                            read the packs and the import image whole to check that they are as
                            written
  env [-0 | --json] [--strict] [--] [command [args...]]
                            with no command, print validated prepared-data variables (exit 0 valid,
                            1 missing/stale, 2 error; empty stdout on 1/2); with a command, run it
                            with Lake's environment plus validated prepared data (warning and plain
                            environment if stale, or exit 1 with --strict)
  clean [names]             delete prepared data: all of it, or that of the named packages and of
                            the prepared packages that depend on them
  clean --cache [--unused-for DAYS]
                            delete the entries of the shared cache that no workspace's prepared data
                            uses (and that were not used in the last DAYS days)
  install                   install or update the `paperlean` front end in elan's `bin`
  --version                 print PaperLean's version and the Lean release it is built on; outside
                            a project, the installed PaperLean toolchains"

/-- The edit distance of `a` and `b`. -/
def editDistance (a b : String) : Nat := Id.run do
  let a := a.toList.toArray; let b := b.toList.toArray
  let mut prev := (List.range (b.size + 1)).toArray
  for h : i in [0:a.size] do
    let mut cur := #[i + 1]
    for h' : j in [0:b.size] do
      let c := if a[i] == b[j] then prev[j]! else prev[j]! + 1
      cur := cur.push (min c (min (prev[j + 1]! + 1) (cur[j]! + 1)))
    prev := cur
  return prev[b.size]!

/-- The package of `ws` named `name`, or the package of its library named `name`: an exact match,
else a case-insensitive one; otherwise why not. -/
def findPackage (ws : Workspace) (name : String) : Except String Package := do
  let pkgs := ws.packages
  -- every package and library by name, with what to call it in a message
  let cands : Array (String × String × Package) := pkgs.flatMap fun pkg =>
    #[(pkg.prettyName, s!"package {pkg.prettyName}", pkg)] ++
      pkg.leanLibs.map fun lib =>
        let n := lib.name.toString (escape := false)
        (n, s!"library {n} of {pkg.prettyName}", pkg)
  let pick (ms : Array (String × String × Package)) : Option (Except String Package) :=
    let ps := ms.foldl (init := #[]) fun (ps : Array Package) (_, _, p) =>
      if ps.any (·.baseName == p.baseName) then ps else ps.push p
    if h : ps.size = 1 then some (.ok ps[0])
    else if ps.size > 1 then
      some (.error s!"'{name}' matches several packages: {", ".intercalate (ms.map (·.2.1)).toList}")
    else none
  if let some r := pick (cands.filter (·.1 == name)) then return ← r
  if let some r := pick (cands.filter (·.1.toLower == name.toLower)) then return ← r
  let all := ", ".intercalate (pkgs.map (·.prettyName)).toList
  let closest := cands.foldl (init := none) fun best? (n, descr, _) =>
    let d := editDistance n.toLower name.toLower
    match best? with
    | some (_, bd) => if d < bd then some (descr, d) else best?
    | none => some (descr, d)
  match closest with
  | some (descr, d) =>
    if d ≤ max 2 (name.length / 3) then
      throw s!"there is no package or library '{name}'; did you mean the {descr}? The packages are: {all}"
    else throw s!"there is no package or library '{name}'. The packages are: {all}"
  | none => throw s!"there is no package or library '{name}'"

/-- How the variables of prepared data are set, and whether prepared data is used. -/
def dataUse (ws : Workspace) : IO String := do
  if ← explicitDataVars then
    let set ← dataVars.filterM fun v => return (← IO.getEnv v).isSome
    return s!"not used: {", ".intercalate set.toList} set explicitly (explicit variables win; \
      unset them to use the prepared data)"
  match ← readPreparedData ws.dir with
  | none => return "none prepared: run `paperlean prepare`"
  | some (.error e) => return s!"not used: {e}; run `paperlean prepare`"
  | some (.ok d) =>
    match d.mismatch? with
    | some why => return s!"not used: {why}; run `paperlean prepare`"
    | none =>
      if d.isEmpty then
        if !d.cache.isEmpty && ws.packages.all (·.baseName == ws.root.baseName) then
          return "no dependencies to prepare"
        return "none prepared: run `paperlean prepare`"
      let packs := d.packFiles (dataDir ws.dir)
      let ignored ← packs.filterMapM fun p => do
        let why ← Lean.PaperLean.OLeanPack.whyIgnored p.toString
        return if why.isEmpty then none else some s!"{p}: {why}"
      let native ← d.libs.filterM (nativeEntryUsable d.cache)
      -- (an image of other packs, e.g. of a pack rebuilt under the same name, is ignored by `lean`)
      let image ← do
        if !(← importImageUsable (dataDir ws.dir) d.image?) then pure false
        else imageMatchesPacks (dataDir ws.dir) d.image? (String.intercalate ":" (packs.map (·.toString)).toList)
      let nativeBad := native.size < d.native.size
      let imageBad := d.image?.isSome && !image
      let badNote :=
        if nativeBad && imageBad then "; import image and native data are missing or unusable; run `paperlean prepare`"
        else if imageBad then "; import image is missing or unusable; run `paperlean prepare`"
        else if nativeBad then "; native data is missing or unusable; run `paperlean prepare`"
        else ""
      let some first := ignored[0]?
        | return s!"used: {packs.size} pack(s){if image then ", an import image" else ""}\
            {if native.isEmpty then "" else s!", {native.size} native libraries"}{badNote}"
      let more := if ignored.size > 1 then s!" (and {ignored.size - 1} more)" else ""
      if ignored.size == packs.size then return s!"not used: {first}{more}; run `paperlean prepare`"
      return s!"used in part: {packs.size - ignored.size} of {packs.size} pack(s), but not {first}{more}; \
        run `paperlean prepare`"

/-- PaperLean release version displayed by CLI commands (reports `0.2.8-lean4.36.0` when
`pl-stock-hook` overlays the `0.2.7-lean4.36.0` runtime library, while preserving
`Lean.PaperLean.version` for `.paperlean` side-file headers). -/
def cliVersion : String :=
  if Lean.PaperLean.version == "0.2.7-lean4.36.0" then "0.2.8-lean4.36.0"
  else Lean.PaperLean.version

/-- The Lean release PaperLean is built on: the part of its version after `-lean`. -/
def upstreamVersion : String :=
  match Lean.PaperLean.version.splitOn "-lean" with
  | [_, v] => v
  | _ => Lean.versionString

/-- The Lean version that a `lean-toolchain` names, e.g. `4.35.0-rc3` for `leanprover/lean4:v4.35.0-rc3`. -/
def toolchainVersion (tc : String) : String :=
  let tc := (tc.dropEndWhile Char.isWhitespace).toString
  let v := match tc.splitOn ":" with | [_, v] => v | _ => tc
  if v.startsWith "v" then (v.drop 1).toString else v

/-- The build githash in the header of the `.olean` file `f` (`library/module.cpp`, `olean_header`). -/
def oleanGithash? (f : FilePath) : IO (Option String) := do
  let bytes ← (← IO.FS.Handle.mk f .read).read 80
  if bytes.size < 80 then return none
  return (String.fromUTF8? (bytes.extract 40 80)).map fun s => (s.takeWhile (· != '\x00')).toString

/-- An `.olean` file below `dir`, from the files of a directory before its subdirectories. -/
partial def oleanBelow? (dir : FilePath) : IO (Option FilePath) := do
  let entries ← dir.readDir
  if let some e := entries.find? (·.fileName.endsWith ".olean") then
    return some e.path
  for e in entries do
    if ← e.path.isDir then
      if let some f ← oleanBelow? e.path then return some f
  return none

/-- An `.olean` file of `pkg`: that of a root module of one of its libraries, else any. -/
def someOLean? (pkg : Package) : IO (Option FilePath) := do
  for lib in pkg.leanLibs do
    for root in lib.roots do
      let f := Lean.modToFilePath pkg.leanLibDir root "olean"
      if ← f.pathExists then return some f
  if ← pkg.leanLibDir.isDir then oleanBelow? pkg.leanLibDir else return none

/-- Why the dependencies do not match this PaperLean, if they do not: a dependency whose `.olean`
files another Lean built, or that is not built and asks for another Lean release; and notes on those
that ask for another Lean release but that this Lean built (which decides whether the build rebuilds
them). -/
def dependencyMismatches (ws : Workspace) : IO (Array String × Array String) := do
  let mut out := #[]
  let mut notes := #[]
  for pkg in dependencies ws do
    let tcFile := pkg.dir / "lean-toolchain"
    let mut asks := #[]
    if ← tcFile.pathExists then
      let v := toolchainVersion (← IO.FS.readFile tcFile)
      if v != upstreamVersion then
        asks := #[s!"{pkg.prettyName} asks for Lean {v} (its lean-toolchain)"]
    let gh? ← match ← someOLean? pkg with
      | some f => oleanGithash? f
      | none => pure none
    match gh? with
    | some gh =>
      if gh != Lean.githash then
        out := out ++ asks |>.push s!"{pkg.prettyName} was built by another Lean (githash {gh.take 12})"
      else
        notes := notes ++ asks.map (· ++ ", but this Lean built it")
    | none => out := out ++ asks
  return (out, notes)

/-- How many packed modules of the used prepared data changed since packing, if any did: a task, as
it takes a `stat` of every packed file. -/
def staleNote (ws : Workspace) : BaseIO (Task String) := do
  let some (.ok d) ← readPreparedData ws.dir | return .pure ""
  if d.mismatch?.isSome || (← explicitDataVars) then return .pure ""
  BaseIO.asTask (prio := .dedicated) do
    let mut stale := 0
    let mut total := 0
    for p in d.deps.filter (!·.binding.isEmpty) do
      let binding := dataDir ws.dir / p.binding
      if let .ok (s, t) ← (Lean.PaperLean.OLeanPack.staleness binding.toString).toBaseIO then
        stale := stale + s; total := total + t
    if let (some base, delta?) := rootPacks d then
      let packs := (delta?.toArray.push base).map fun (p : String) => dataDir ws.dir / p
      if let .ok (s, t) ← (packStaleness ws.root packs).toBaseIO then
        stale := stale + s; total := total + t
    if stale == 0 then return ""
    return s!"{stale} of {total} packed modules changed since packing and are read from disk \
      (run `paperlean prepare`)"

/-- `l` as `paperlean status` tells of it, where no import has looked at its modules: `currentFindings`,
only for modules that still exist, and with what was found only of the files of the pack in use. -/
def statusFindings (ws : Workspace) (d : PreparedData) (l : PreparedNative) : IO PreparedNative := do
  let l ← match ws.packages.find? (pkgKey · == l.pkg), d.deps.find? (·.pkg == l.pkg) with
    | some pkg, some p => keptFindings pkg (dataDir ws.dir / p.binding) l
    | _, _ => pure l
  let l := currentFindings ws l
  let exist (m : String) : IO Bool := match ws.findModule? m.toName with
    | some mod => mod.leanFile.pathExists
    | none => pure false
  return { l with
    interpreted := ← l.interpreted.filterM (exist ·.1)
    importers := ← l.importers.filterM exist
    plugin := ← l.plugin.filterM (exist ·.1)
    others := ← l.others.filterM exist
    outdated := ← l.outdated.filterM exist }

/-- Whether a dependency's binding resolves to the same canonical `leanLibDir` as the workspace's
current dependency (catches symlink retargeting or dangling symlinks). -/
def bindingMatchesPkg (binding : FilePath) (pkg : Package) : IO Bool := do
  let .ok pkgReal ← (IO.FS.realPath pkg.leanLibDir).toBaseIO | return false
  let .ok roots ← (Lean.PaperLean.OLeanPack.roots binding.toString).toBaseIO | return false
  if roots.isEmpty then return false
  roots.anyM fun r => do
    match ← (IO.FS.realPath (FilePath.mk r)).toBaseIO with
    | .ok rootReal => return rootReal == pkgReal
    | .error _ => return false

/-- What `paperlean status` says of the data of the dependency package `p` of `d`: whether Lean reads its
pack and how many of its modules changed since they were bound, and whether its native library is in
the cache. -/
def packStatus (ws : Workspace) (d : PreparedData) (p : PreparedPackage) : IO String := do
  if p.pack.isEmpty then return "it has no built modules"
  let binding := dataDir ws.dir / p.binding
  let name := (p.pack.splitOn "/").getLast!
  let why ← Lean.PaperLean.OLeanPack.whyIgnored binding.toString
  let pack ← if !why.isEmpty then pure s!"its pack {name} is not used ({why}); run `paperlean prepare`" else
    let pkgMatch ← match ws.packages.find? (pkgKey · == p.pkg) with
      | some pkg => bindingMatchesPkg binding pkg
      | none => pure true
    if !pkgMatch then
      pure s!"its pack {name} targets a different directory (package root changed since packing); run `paperlean prepare`"
    else
    let stalenessRes ← match ws.packages.find? (pkgKey · == p.pkg) with
      | some pkg => (packStaleness pkg #[binding]).toBaseIO
      | none => (Lean.PaperLean.OLeanPack.staleness binding.toString).toBaseIO
    match stalenessRes with
    | .ok (s, t) => pure s!"pack {name} of the cache ({t} modules\
        {if s > 0 then s!", {s} changed since and read from disk" else ""})"
    | .error e => pure s!"its pack {name} is not used ({e}); run `paperlean prepare`"
  let native ← match d.libs.find? (·.pkg == p.pkg) with
    | some l =>
      if l.entry.isEmpty then pure "" else
      let name := (l.entry.splitOn "/").getLast!
      if ← nativeEntryUsable d.cache l then pure s!", native library {name}"
      else
        let missing := !(← ((d.cache : FilePath) / l.manifest).pathExists) ||
          !(← ((d.cache : FilePath) / l.lib).pathExists)
        pure s!", its native library {name} is {if missing then "missing from" else "unusable in"} the cache; \
          run `paperlean prepare`"
    | none => pure ""
  return pack ++ native

inductive EnvFormat where
  | lines | nul | json
  deriving BEq

inductive PreparedEnvStatus where
  | valid (vars : Array (String × String))
  | stale (why : String)
  | error (why : String)

/-- Validates the workspace's prepared data without mutating it or taking exclusive locks: checks
`env.json`, build/version match, dependency coverage, pack usability and binding staleness, root
pack staleness, import image receipt and pack match, and native library usability. Returns absolute
variable values plus a deterministic `PAPERLEAN_DATA_ID` digest. -/
def validatePreparedEnv (ws : Workspace) : IO PreparedEnvStatus := do
  let wsDir ← if ws.dir.isAbsolute then pure ws.dir else pure ((← IO.currentDir) / ws.dir)
  let dir := dataDir wsDir
  let text? ← preparedDataText wsDir
  let envText := match text? with
    | some (.ok t) => t
    | _ => ""
  match parsePreparedData wsDir text? with
  | none => return .stale "no prepared data; run `paperlean prepare`"
  | some (.error e) => return .error e
  | some (.ok d) =>
    if let some why := d.mismatch? then
      return .stale s!"{why}; run `paperlean prepare`"
    if d.isEmpty then
      return .stale "no prepared data; run `paperlean prepare`"
    let wsDeps := dependencies ws
    for pkg in wsDeps do
      let key := pkgKey pkg
      match d.deps.find? (·.pkg == key) with
      | none =>
        if ← hasCurrentPackableModule pkg then
          return .stale s!"package {pkg.prettyName} is not prepared; run `paperlean prepare`"
      | some p =>
        if p.binding.isEmpty && (← hasCurrentPackableModule pkg) then
          return .stale s!"package {pkg.prettyName} now has built modules; run `paperlean prepare`"
    for p in d.deps do
      unless wsDeps.any (pkgKey · == p.pkg) do
        return .stale s!"prepared package {p.pkg} is no longer a workspace dependency; run `paperlean prepare`"
    let packs := d.packFiles dir
    for p in packs do
      let why ← Lean.PaperLean.OLeanPack.whyIgnored p.toString
      if !why.isEmpty then
        return .stale s!"{p}: {why}; run `paperlean prepare`"
    let mut depChecks : Array (PreparedPackage × Package × FilePath) := #[]
    for p in d.deps do
      if p.binding.isEmpty then continue
      let binding := dir / p.binding
      let some pkg := wsDeps.find? (pkgKey · == p.pkg)
        | return .stale s!"prepared package {p.pkg} is no longer a workspace dependency; run `paperlean prepare`"
      unless ← bindingMatchesPkg binding pkg do
        return .stale s!"{pkg.prettyName}: package directory target changed; run `paperlean prepare`"
      depChecks := depChecks.push (p, pkg, binding)
    let tcTask? ← match d.toolchain? with
      | some t =>
        let tcPack := (d.cache : FilePath) / t
        some <$> IO.asTask (prio := .dedicated) (dirPackStaleness ws.lakeEnv.lean.leanLibDir #[tcPack])
      | none => pure none
    let mut depTasks : Array (PreparedPackage × Task (Except IO.Error (Nat × Nat))) := #[]
    for (p, pkg, binding) in depChecks do
      let task ← IO.asTask (prio := .dedicated) (packStaleness pkg #[binding])
      depTasks := depTasks.push (p, task)
    let rootTask? ← match rootPacks d with
      | (some base, delta?) =>
        let rpacks := (delta?.toArray.push base).map fun (p : String) => dir / p
        some <$> IO.asTask (prio := .dedicated) (packStaleness ws.root rpacks)
      | (none, _) => pure none
    let mut firstStale? : Option String := none
    if let some task := tcTask? then
      match ← IO.wait task with
      | .error e =>
        firstStale? := firstStale? <|> some s!"Lean's library: {e}; run `paperlean prepare`"
      | .ok (s, t) =>
        if s > 0 || t == 0 then
          firstStale? := firstStale? <|> some s!"Lean's library: {s} of {t} packed modules changed; run `paperlean prepare`"
    for (p, task) in depTasks do
      match ← IO.wait task with
      | .error e =>
        firstStale? := firstStale? <|> some s!"{p.pkg}: {e}; run `paperlean prepare`"
      | .ok (s, t) =>
        if s > 0 || t == 0 then
          firstStale? := firstStale? <|> some s!"{p.pkg}: {s} of {t} packed modules changed; run `paperlean prepare`"
    if let some task := rootTask? then
      match ← IO.wait task with
      | .error e =>
        firstStale? := firstStale? <|> some s!"{ws.root.prettyName}: {e}; run `paperlean prepare`"
      | .ok (s, t) =>
        if s > 0 || t == 0 then
          firstStale? := firstStale? <|> some s!"{ws.root.prettyName}: {s} of {t} root modules changed; run `paperlean prepare`"
    if let some why := firstStale? then
      return .stale why
    let packsStr := ":".intercalate (packs.map (·.toString)).toList
    if d.image?.isSome then
      let imgOk ← importImageUsable dir d.image?
      let matchOk ← if imgOk then imageMatchesPacks dir d.image? packsStr else pure false
      unless imgOk && matchOk do
        return .stale "import image is missing or out of date; run `paperlean prepare`"
    let mut verifiedManifests : Array String := #[]
    for l in d.libs do
      if l.modules > 0 && !l.failed then
        unless ← nativeEntryUsable d.cache l do
          return .stale s!"native library of {l.pkg} is missing or unusable; run `paperlean prepare`"
        verifiedManifests := verifiedManifests.push l.manifest
    if d.native != verifiedManifests then
      return .stale "native libraries are missing or out of date; run `paperlean prepare`"
    let baseVars := d.vars dir
    if baseVars.isEmpty then
      return .stale "no prepared data; run `paperlean prepare`"
    let vars := baseVars.push (dataMarker, dir.toString)
    let realDir := (← (IO.FS.realPath dir).toBaseIO).toOption.getD dir
    let mut fpParts : Array String := #["paperlean-data-id-v1", dir.toString, realDir.toString, envText]
    let idFiles := packs ++ d.image?.toArray.map (fun (f : String) => dir / f) ++
      d.native.map fun (f : String) => (d.cache : FilePath) / f
    for f in idFiles do
      let idStr := match ← Lean.PaperLean.fileIdentity f.toString with
        | some b => Lean.PaperLean.identityText b
        | none => "missing"
      fpParts := fpParts.push s!"{f.toString}={idStr}"
    let dataId := Lean.PaperLean.OLeanPack.hashBytes ("\n".intercalate fpParts.toList).toUTF8
    return .valid (vars.push (dataIdVar, dataId))

/-- Runs `paperlean env`: prints validated prepared-data variables or executes a command with Lake's
environment plus those variables. -/
def envCmd (ws : Workspace) (args : List String) : IO UInt32 := do
  let mut fmt? : Option EnvFormat := none
  let mut strict := false
  let mut rest := args
  let mut cmd? : Option (String × List String) := none
  while !rest.isEmpty && cmd?.isNone do
    match rest with
    | "-0" :: r =>
      if fmt?.any (· != .nul) then
        IO.eprintln "paperlean: -0 and --json cannot be used together"
        return 2
      fmt? := some .nul; rest := r
    | "--json" :: r =>
      if fmt?.any (· != .json) then
        IO.eprintln "paperlean: -0 and --json cannot be used together"
        return 2
      fmt? := some .json; rest := r
    | "--strict" :: r =>
      strict := true; rest := r
    | "--" :: r =>
      match r with
      | c :: ca => cmd? := some (c, ca); rest := []
      | [] =>
        IO.eprintln "paperlean: missing command after '--'"
        return 2
    | arg :: r =>
      if arg.startsWith "-" then
        IO.eprintln s!"paperlean: unknown option '{arg}' for 'env'"
        return 2
      cmd? := some (arg, r); rest := []
    | [] => pure ()
  match cmd? with
  | none =>
    let fmt := fmt?.getD .lines
    match ← validatePreparedEnv ws with
    | .valid vars =>
      match fmt with
      | .lines =>
        for (k, v) in vars do
          IO.println s!"{k}={v}"
      | .nul =>
        let mut out := ByteArray.empty
        for (k, v) in vars do
          out := out ++ s!"{k}={v}".toUTF8
          out := out.push 0
        let stdout ← IO.getStdout
        stdout.write out
        stdout.flush
      | .json =>
        let obj := Json.mkObj (vars.toList.map fun (k, v) => (k, Json.str v))
        IO.println obj.compress
      return 0
    | .stale why =>
      IO.eprintln s!"paperlean: {why}"
      return 1
    | .error why =>
      IO.eprintln s!"paperlean: {why}"
      return 2
  | some (cmd, cmdArgs) =>
    if fmt?.isSome then
      IO.eprintln "paperlean: -0 and --json cannot be used with a command"
      return 2
    let managed := dataVars ++ #[dataMarker, dataIdVar]
    let baseEnv := ws.augmentedEnvVars.filter fun (k, _) => !managed.contains k
    let spawnCmd (env : Array (String × Option String)) : IO UInt32 := do
      try
        let child ← IO.Process.spawn { cmd, args := cmdArgs.toArray, env }
        child.wait
      catch e =>
        IO.eprintln s!"paperlean: cannot run '{cmd}': {e}"
        return 127
    match ← validatePreparedEnv ws with
    | .valid vars =>
      let overlay := managed.map fun k => (k, (vars.find? (·.1 == k)).map (·.2))
      spawnCmd (baseEnv ++ overlay)
    | .stale why =>
      if strict then
        IO.eprintln s!"paperlean: {why}"
        return 1
      IO.eprintln s!"paperlean: warning: {why}; running with plain lake environment"
      let clear := managed.map fun k => (k, none)
      spawnCmd (baseEnv ++ clear)
    | .error why =>
      if strict then
        IO.eprintln s!"paperlean: {why}"
        return 2
      IO.eprintln s!"paperlean: warning: {why}; running with plain lake environment"
      let clear := managed.map fun k => (k, none)
      spawnCmd (baseEnv ++ clear)

def status (ws : Workspace) (verify := false) : IO UInt32 := do
  IO.println s!"PaperLean {cliVersion}, build {Lean.PaperLean.build} \
    (Lean {Lean.versionString}, {Lean.githash})"
  IO.println s!"workspace: {ws.dir}"
  IO.println s!"prepared data ({dataDir ws.dir}): {← dataUse ws}"
  if let some (.ok d) ← readPreparedData ws.dir then
    let deps := if d.mismatch?.isNone then d.deps else #[]
    for pkg in dependencies ws do
      match deps.find? (·.pkg == pkgKey pkg) with
      | some p => IO.println s!"  package {pkg.prettyName}: prepared: {← packStatus ws d p}"
      | none => IO.println s!"  package {pkg.prettyName}: not prepared"
    if let some t := d.toolchain? then
      let tcPack := (d.cache : FilePath) / t
      let why ← Lean.PaperLean.OLeanPack.whyIgnored tcPack.toString
      if !why.isEmpty then
        IO.println s!"  Lean's library: its pack is not used ({why})"
      else
        match ← (dirPackStaleness ws.lakeEnv.lean.leanLibDir #[tcPack]).toBaseIO with
        | .ok (0, _) => IO.println "  Lean's library: packed"
        | .ok (s, tot) => IO.println s!"  Lean's library: packed ({tot} modules, {s} changed since and read from disk)"
        | .error e => IO.println s!"  Lean's library: its pack is not used ({e})"
    let unavailable ← d.libs.filterM fun l => do
      return l.modules > 0 && !(← nativeEntryUsable d.cache l)
    for line in ← currentSummary ws d.libs d.summary do
      let line := match unavailable.find? (fun l => line.startsWith s!"{l.pkg}: ") with
        | some l => s!"{l.pkg}: unavailable (its cache entry is missing or unusable; run `paperlean prepare`)"
        | none => line
      IO.println s!"  native library of {line}"
    for l in ← d.libs.mapM (statusFindings ws d) do
      for (m, why) in l.interpreted do
        IO.println s!"    {m} runs in the interpreter where no plugin loads it: {why}"
      for m in l.importers do
        IO.println s!"    {m} runs in the interpreter where no plugin loads it: it imports one that does"
      for (m, why) in l.plugin do
        IO.println s!"    {m} loads as a plugin, not from the prepared library: {why}"
      for m in l.others do
        IO.println s!"    {m} is in no default library of its package, so it runs in the interpreter \
          where no plugin loads it"
      for m in l.outdated do
        IO.println s!"    {m} runs in the interpreter where no plugin loads it: what `paperlean prepare` \
          found of it may no longer hold"
    -- the files of the data, of the workspace and of the cache, with what `--verify` reads them as
    let inData (f : String) := dataDir ws.dir / f
    let inCache (f : String) := (d.cache : FilePath) / f
    let packs := d.packs.map inData ++
      (d.toolchain?.toArray ++ (d.deps.filter (!·.pack.isEmpty)).map (packFile ·.pack)).map inCache
    let files := packs.map (·, "pack") ++ d.image?.toArray.map (inData · , "image") ++
      d.native.map (inCache ·, "")
    for (file, kind) in files do
      -- (another command may delete it meanwhile)
      if let .ok md ← file.metadata.toBaseIO then
        let f := file.toString
        let stale ← if f.endsWith "/root.paperlean" then
            -- with the pack of its changes
            let packs := ((rootPacks d).2.toArray.map fun (p : String) => dataDir ws.dir / p).push file
            match ← (packStaleness ws.root packs).toBaseIO with
            | .ok (s, t) => pure s!", {s} of {t} modules changed since packing"
            | .error e => pure s!", {e}"
          else if f.endsWith ".delta.paperlean" then
            pure s!", the modules of {ws.root.prettyName} that changed since its pack was written"
          else pure ""
        let verified ← match verify, kind with
          | true, "pack" =>
            match ← Lean.PaperLean.OLeanPack.verify f with
            | "" => pure ", verified"
            | why => pure s!", not usable: {why}"
          | true, "image" =>
            match ← verifyImportImage file with
            | "" => pure ", verified"
            | why => pure s!", not usable: {why}"
          | _, _ => pure ""
        IO.println s!"  {file}: {showBytes md.byteSize.toNat}{stale}{verified}"
      else
        IO.println s!"  {file}: missing"
  for v in dataVars do
    IO.println s!"{v}: {(← IO.getEnv v).getD "(not set)"}"
  return 0

/-- `paperlean clean --cache`: deletes the entries of this build's part of the cache that no registered
workspace uses and that were not used in the last `unusedFor` seconds (`Cache.collect`). -/
def cleanCache (unusedFor : Nat) : IO UInt32 := do
  let some root ← Cache.root? | IO.println "There is no cache."; return 0
  let cdir := Cache.buildDir root
  unless ← cdir.isDir do
    IO.println s!"There is no cache of this build in {root}."
    return 0
  let c ← Cache.collect cdir unusedFor
  IO.println s!"Deleted {c.deleted} entries of the cache in {cdir} ({showBytes c.bytes}); {c.kept} are kept."
  return 0

def clean (ws : Workspace) (names : List String) : LoggerIO UInt32 := do
  let dir := dataDir ws.dir
  let mut pkgs := #[]
  for n in names do
    match findPackage ws n with
    | .ok pkg => pkgs := pkgs.push pkg
    | .error e => IO.eprintln s!"paperlean: {e}. Nothing was deleted."; return 1
  if pkgs.isEmpty then
    let hbDir := Heartbeats.heartbeatsDir ws.dir
    let hasHb ← hbDir.pathExists
    let .ok md ← dir.symlinkMetadata.toBaseIO | do
      if hasHb then
        removePath hbDir
        IO.println s!"Deleted heartbeat records in {hbDir}."
      else
        IO.println "There is no prepared data."
      return 0
    withDataLock dir do
      -- (a symbolic link in its place, as to a larger disk, stays for the next `prepare`)
      if md.type == .symlink && (← dir.isDir) then
        for e in ← dir.readDir do removePath e.path
      else
        removePath dir
      if hasHb then removePath hbDir
    IO.println s!"Deleted the prepared data in {dir}."
    return 0
  unless ← dir.isDir do
    IO.println "There is no prepared data."
    return 0
  if pkgs.any (·.baseName == ws.root.baseName) then
    let msg ← withDataLock dir do
      match ← readPreparedData ws.dir with
      | some (.ok d) =>
        let roots := d.packs.filter (·.startsWith "root-")
        ({ d with packs := d.packs.filter (!·.startsWith "root-") }).install dir
        -- (`env.json` holds only paths `<directory>/<file>` of the data directory)
        for p in roots do removePath (dir / ((p.splitOn "/").headD ""))
        return s!"Deleted the pack of {ws.root.prettyName}."
      | some (.error e) =>
        PreparedData.empty.install dir
        return damagedNote e
      | none => return "There is no prepared data."
    IO.println msg
  let deps := pkgs.filter (·.baseName != ws.root.baseName)
  if deps.isEmpty then return 0
  cleanPackages ws deps

/-- The front end in elan's `bin`: the same for every version of PaperLean. It finds the Lake
workspace and the PaperLean toolchain for the Lean version of its `lean-toolchain` (the newest of
those installed), and runs that toolchain's `paperlean`, or says what is missing. The project keeps
its own toolchain, which plain `lake` commands use. `PAPERLEAN_TOOLCHAIN` (a toolchain name or path)
chooses another; a project whose toolchain is PaperLean uses it. `toolchain` is the PaperLean
toolchain that installed it, suggested for its Lean version. -/
def frontEnd (toolchain : String) : String := s!"#!/bin/sh
# The `paperlean` command: runs the PaperLean toolchain for the Lean version of the Lake workspace.
# Installed by `paperlean install`; the same for every version of PaperLean.
ELAN_HOME=$\{ELAN_HOME:-$HOME/.elan}
suggested='{toolchain}'
# `paperlean --version` where no toolchain can be chosen: the installed PaperLean toolchains
version=''
[ $# = 1 ] && case $1 in --version|version) version=1 ;; esac
installed() \{
  echo \"paperlean: $1; the installed PaperLean toolchains:\"
  n=0
  for d in \"$ELAN_HOME\"/toolchains/*; do
    [ -x \"$d/bin/paperlean\" ] || continue
    n=$((n + 1))
    echo \"  $(basename \"$d\" | sed 's|---|:|; s|--|/|')\"
  done
  [ $n -gt 0 ] && exit 0
  echo \"  none\"
  exit 1
}
dir=$(pwd -P)
ws=''
while :; do
  if [ -f \"$dir/lakefile.lean\" ] || [ -f \"$dir/lakefile.toml\" ]; then ws=$dir; break; fi
  [ \"$dir\" = / ] && break
  dir=$(dirname \"$dir\")
done
if [ -z \"$ws\" ]; then
  [ -n \"$version\" ] && installed \"not inside a Lake workspace\"
  echo \"paperlean: not inside a Lake workspace (no lakefile.lean or lakefile.toml in $(pwd) or above).\" >&2
  echo \"Run it in a Lake project.\" >&2
  exit 1
fi
tcdir_of() \{
  case $1 in
    /*) printf '%s' \"$1\" ;;
    *) printf '%s/toolchains/%s' \"$ELAN_HOME\" \"$(printf '%s' \"$1\" | sed 's|/|--|g; s|:|---|g')\" ;;
  esac
}
# the project's toolchain
dir=$ws
ptc=''
while :; do
  if [ -f \"$dir/lean-toolchain\" ]; then ptc=$(sed -n '1s/^[[:space:]]*//; 1s/[[:space:]]*$//p' \"$dir/lean-toolchain\"); break; fi
  [ \"$dir\" = / ] && break
  dir=$(dirname \"$dir\")
done
# as elan names it: a toolchain installed or linked under the name keeps it, a path too; otherwise a
# release of an origin, e.g. leanprover/lean4:v4.35.0-rc3 for 4.35.0-rc3
if [ -n \"$ptc\" ] && [ ! -e \"$ELAN_HOME/toolchains/$ptc\" ]; then
  case $ptc in
    /*) ;;
    *)
      case $ptc in
        *:*) origin=$\{ptc%%:*}; rel=$\{ptc#*:} ;;
        *) origin=leanprover/lean4; rel=$ptc ;;
      esac
      case $rel in
        nightly*) case $origin in *-nightly) ;; *) origin=$origin-nightly ;; esac ;;
        [0-9]*) rel=v$rel ;;
      esac
      ptc=$origin:$rel ;;
  esac
fi
tc=$\{PAPERLEAN_TOOLCHAIN:-}
if [ -z \"$tc\" ]; then
  if [ -z \"$ptc\" ]; then
    [ -n \"$version\" ] && installed \"the project in $ws has no lean-toolchain file\"
    echo \"paperlean: the project in $ws has no lean-toolchain file, so its Lean version is unknown.\" >&2
    exit 1
  fi
  if [ -x \"$(tcdir_of \"$ptc\")/bin/paperlean\" ]; then
    tc=$ptc
  else
    case $ptc in
      *:v*-lean*)
        # a PaperLean release that is not installed
        [ -n \"$version\" ] && installed \"the project's toolchain $ptc is not installed\"
        echo \"paperlean: the project's toolchain $ptc is not installed. Install it with:\" >&2
        echo \"  elan toolchain install $ptc\" >&2
        exit 1 ;;
    esac
    # the Lean version, e.g. 4.35.0-rc3 for leanprover/lean4:v4.35.0-rc3
    ver=$\{ptc##*:}
    ver=$\{ver#v}
    # the installed release for it of the newest PaperLean version, e.g.
    # qinz1yang--PaperLean---v0.1.0-lean4.35.0-rc3
    tc=$(ls -d \"$ELAN_HOME\"/toolchains/*-lean\"$ver\" 2>/dev/null |
      while read -r d; do [ -x \"$d/bin/paperlean\" ] && printf '%s\\t%s\\n' \"$\{d##*---v}\" \"$d\"; done |
      sort -V | tail -n 1 | cut -f 2-)
    if [ -z \"$tc\" ]; then
      [ -n \"$version\" ] && installed \"no PaperLean toolchain for Lean $ver (the project's toolchain is $ptc)\"
      echo \"paperlean: no PaperLean toolchain for Lean $ver (the project's toolchain is $ptc) is installed.\" >&2
      case $suggested in
        *-lean\"$ver\") echo \"Install it with:\" >&2; echo \"  elan toolchain install $suggested\" >&2 ;;
        *:*) echo \"Install the PaperLean release for Lean $ver, e.g.:\" >&2
             echo \"  elan toolchain install $\{suggested%%:*}:v<version>-lean$ver\" >&2 ;;
        *) echo \"Install the PaperLean release for Lean $ver with elan.\" >&2 ;;
      esac
      exit 1
    fi
  fi
fi
tcdir=$(tcdir_of \"$tc\")
if [ ! -x \"$tcdir/bin/paperlean\" ]; then
  echo \"paperlean: the toolchain $tc is not an installed PaperLean toolchain.\" >&2
  exit 1
fi
# Lake sees the toolchain that elan gives `lake` in the project, by which its downloads and caches
# are keyed, not this PaperLean one
export ELAN_HOME
if [ -n \"$ptc\" ]; then ELAN_TOOLCHAIN=$ptc; export ELAN_TOOLCHAIN; else unset ELAN_TOOLCHAIN; fi
cd \"$ws\" && exec \"$tcdir/bin/paperlean\" \"$@\"
"

def install : IO UInt32 := do
  let some home ← (do
      if let some h ← IO.getEnv "ELAN_HOME" then return some (FilePath.mk h)
      return (← IO.getEnv "HOME").map (FilePath.mk · / ".elan")) | do
    IO.eprintln "paperlean: neither ELAN_HOME nor HOME is set"; return 1
  let bin := home / "bin"
  unless ← bin.isDir do
    IO.eprintln s!"paperlean: {bin} does not exist; install elan first (https://github.com/leanprover/elan)."
    return 1
  -- this toolchain's name, as elan sets it for `lake`, else from the directory elan installed it in
  -- (the front end sets the project's toolchain); none if neither is a PaperLean release
  let toolchain ← do
    let tc := (← IO.getEnv "ELAN_TOOLCHAIN").getD ""
    if (paperleanVersionOf? tc).isSome then pure tc else
    let tc := match ((← IO.appDir).parent.bind (·.fileName)).getD "" |>.splitOn "---" with
      | [origin, ver] => s!"{origin.replace "--" "/"}:{ver}"
      | _ => ""
    pure (if (paperleanVersionOf? tc).isSome then tc else "")
  let file := bin / "paperlean"
  let tmp ← writeSibling file (← IO.Process.getPID) fun h => h.putStr (frontEnd toolchain)
  try
    IO.setAccessRights tmp {
      user := { read := true, write := true, execution := true }
      group := { read := true, execution := true }, other := { read := true, execution := true } }
    IO.FS.rename tmp file
  catch err =>
    discard <| (IO.FS.removeFile tmp).toBaseIO
    throw err
  IO.println s!"Installed the paperlean command as {file}.\nA project keeps its Lean toolchain, which \
    `lake build` uses; in a project, `paperlean build` builds it with the PaperLean toolchain for its \
    Lean version."
  return 0

/-- Where the files of a `paperlean` command are: in `.lake`, and if that takes no new files in the root
package's build directory, which a compile of its modules writes to anyway. -/
def runDirs (ws : Workspace) : Array FilePath :=
  #[ws.dir / ".lake", ws.root.buildDir]

/-- A file to which the `lean` processes of the `paperlean` command of this process write, a side file
`<pfx><pid>.paperlean` of the first of `runDirs` that can have it, as what they write would be lost
otherwise; `none` if neither can. Removes what ended runs left, if it can. -/
def runFile (ws : Workspace) (pfx : String) : BaseIO (Option FilePath) := do
  for dir in runDirs ws do
    if let .ok entries ← dir.readDir.toBaseIO then
      for e in entries do
        if let some pid := (e.fileName.dropPrefix? pfx).bind
            (·.dropSuffix? ".paperlean") |>.bind (·.toString.toNat?) then
          unless ← Lean.PaperLean.processAlive pid.toUInt32 do
            discard <| (IO.FS.removeFile e.path).toBaseIO
  let pid ← IO.Process.getPID
  for dir in runDirs ws do
    discard <| (IO.FS.createDirAll dir).toBaseIO
    let file := dir / s!"{pfx}{pid}.paperlean"
    if ← writeSideFile file "" then
      return some file
  return none

/-- Runs `act`, a run of Lake for a `paperlean` command, with the file of this run (`runFile`) to which
its `lean` processes write their warnings about the prepared data (`PAPERLEAN_WARNINGS`), then reports
them; its exit code. On their standard error, Lake would keep them in its traces. -/
def withWarnings (ws : Workspace) (act : FilePath → IO UInt32) : IO UInt32 := do
  let file? ← runFile ws "paperlean-warnings-"
  -- (with no file, `lean` writes them to its standard error)
  let code ← act (file?.getD (ws.dir / ".lake" / "paperlean-warnings.paperlean"))
  if let some warnings := file? then
    if let .ok text ← (IO.FS.readFile warnings).toBaseIO then
      let n := (text.splitOn "\n").filter (!·.isEmpty) |>.length
      if n > 0 then
        IO.eprintln s!"paperlean: {n} warning(s) about the prepared data, in {warnings}; \
          `paperlean status` shows what is used"
      else
        discard <| (IO.FS.removeFile warnings).toBaseIO
  return code

/-- The variables with which Lake runs for a `paperlean` command: using prepared data and packing
(`accelerated`), with the file for the warnings of its `lean` processes (`withWarnings`). -/
def lakeVars (warnings : FilePath) : Array (String × Option String) :=
  #[(acceleratedVar, some "1"), ("PAPERLEAN_WARNINGS", some warnings.toString)]

/-- Runs this toolchain's `lake` with `args` in the workspace as `paperlean` commands do (`lakeVars`);
its exit code. -/
def spawnLake (ws : Workspace) (args : Array String) (env : Array (String × Option String))
    (warnings : FilePath) : IO UInt32 := do
  let env := env ++ lakeVars warnings
  let child ← IO.Process.spawn { cmd := ws.lakeEnv.lake.lake.toString, args, cwd := ws.dir, env }
  child.wait

/-- Runs this toolchain's `lake` with `args` in the workspace as `paperlean` commands do, then reports
the warnings of its `lean` processes about the prepared data (`withWarnings`); its exit code. -/
def runLake (ws : Workspace) (args : Array String) (env : Array (String × Option String) := #[]) :
    IO UInt32 :=
  withWarnings ws (spawnLake ws args env)

/-- Runs `act` with the variables that a Lake that `spawnLake` starts has: `lakeVars` and those of the
workspace's prepared data, which it sets on loading the workspace (`useWorkspaceData`); restores them
after. -/
def withLakeVars (ws : Workspace) (warnings : FilePath) (act : IO α) : IO α := do
  let names := (lakeVars warnings).map (·.1) ++ dataVars.push dataMarker
  let saved ← names.mapM fun n => return (n, ← IO.getEnv n)
  try
    for (n, v) in lakeVars warnings do Lean.PaperLean.setEnv n v
    useWorkspaceData ws.dir
    act
  finally
    for (n, v) in saved do Lean.PaperLean.setEnv n v

/-- Runs `lake build args` in this process with the loaded workspace (as `Lake.CLI.Main` does), if
it can do so as a Lake of its own would; its exit code, else `none`. -/
public abbrev BuildIn := Workspace → List String → BaseIO (Option UInt32)

/-- What of the dependencies ran in the interpreter in the imports of a build, from its statistics
`stats`: only an import can tell what it does with a module (`ReuseSummary.fallbacks`). What `prepare`
found says why of the modules that these name; of the others it is for `paperlean status` to say. -/
def interpretedSummary (ws : Workspace) (stats : String) : IO (Array String) := do
  let some (.ok d) ← readPreparedData ws.dir | return #[]
  if d.mismatch?.isSome || (← explicitDataVars) then return #[]
  let f := ReuseSummary.fallbacks stats
  let libs := d.libs.map (currentFindings ws)
  let reasons := ({} : Std.HashMap String String).insertMany (libs.flatMap fun l => l.interpreted ++ l.plugin)
  let importers := libs.foldl (·.insertMany ·.importers) ({} : Std.HashSet String)
  let packages := f.modules.filterMap fun (m, _) => (ws.findModule? m.toName).map (·.pkg.prettyName)
  let notBuilt := (← currentSummary ws d.libs d.summary).filter fun l =>
    l.contains ": not built (" && packages.any (l.startsWith s!"{·}: ")
  return notBuilt.map (s!"paperlean: no native library of {·}.") ++
    ReuseSummary.fallbackLines f reasons.get? importers.contains

/-- Runs `act` with the variables that have the `lean` processes of a build write their statistics and
what their imports did with native code to a file, then says what was not accelerated
(`Lake.PaperLean.ReuseSummary`, `interpretedSummary`). Statistics that the user asked for by the
variable go where the user said, and are not summarized. -/
def withReuseSummary (ws : Workspace) (act : IO α) : IO α := do
  let theirs := (← IO.getEnv "PAPERLEAN_REUSE_STATS").isSome
  let noSummary (why : String) : IO Unit :=
    IO.println s!"paperlean: no summary of what was not accelerated: {why}"
  let some stats ← runFile ws "paperlean-reuse-" | do
    let r ← act
    noSummary s!"no file can be written for it, in {" or ".intercalate ((runDirs ws).map (·.toString)).toList}"
    return r
  unless theirs do
    Lean.PaperLean.setEnv "PAPERLEAN_REUSE_STATS" (some stats.toString)
  -- (imports of this package's modules, which no library has, are no fallback; and without prepared
  -- data in use nothing is said about them)
  let inUse := match ← readPreparedData ws.dir with
    | some (.ok d) => d.mismatch?.isNone
    | _ => false
  if inUse && !(← explicitDataVars) then
    Lean.PaperLean.setEnv "PAPERLEAN_NATIVE_STATS" (some stats.toString)
    Lean.PaperLean.setEnv "PAPERLEAN_ROOT_PACKAGE" ws.root.id?
  try
    let r ← act
    match ← (IO.FS.readFile stats).toBaseIO with
    | .ok text =>
      unless theirs do
        (ReuseSummary.lines text ws.dir.toString).forM IO.println
      (← interpretedSummary ws text).forM IO.println
    | .error e => noSummary (toString e)
    return r
  finally
    unless theirs do
      Lean.PaperLean.setEnv "PAPERLEAN_REUSE_STATS" none
    Lean.PaperLean.setEnv "PAPERLEAN_NATIVE_STATS" none
    Lean.PaperLean.setEnv "PAPERLEAN_ROOT_PACKAGE" none
    try IO.FS.removeFile stats catch _ => pure ()

/-- Runs this toolchain's `lake` with `args` in the workspace as `lake` itself runs: for a command
whose prepared data cannot be protected (`withDataInUse`); its exit code. -/
def spawnPlainLake (ws : Workspace) (args : Array String) : IO UInt32 := do
  let env := #[(acceleratedVar, none)]
  let child ← IO.Process.spawn { cmd := ws.lakeEnv.lake.lake.toString, args, cwd := ws.dir, env }
  child.wait

/-- Runs `lake build args` for `paperlean build` as `runLake` does, but in this process if `buildIn`
can; its exit code. -/
def runBuild (ws : Workspace) (args : List String) (buildIn : BuildIn) (serve : Bool := false) : IO UInt32 :=
  withWarnings ws fun warnings => withReuseSummary ws do
    -- the mid-build preparation's entry points for the build in this process (`MidBuild.install`;
    -- upstream Lake calls them through `MidBuildHook`, and plain `lake` never installs them)
    MidBuild.install
    -- opt-in fork servers (off by default unless `--serve` or `PAPERLEAN_LEAN_SERVE=1`), ended with the build
    Server.beginServing serve
    try
      if let some code ← withLakeVars ws warnings (buildIn ws args) then
        return code
      spawnLake ws (#["build"] ++ args.toArray) #[] warnings
    finally
      Server.stopAll

def build (ws : Workspace) (args : List String) (buildIn : BuildIn) : LoggerIO UInt32 := do
  let mut rebuild := false
  let mut serve := false
  let mut refreshRoot := false
  let mut prepareDeps : Array Package := #[]
  let mut officialHb? : Option Heartbeats.CheckMode := none
  let mut stockAdaptV3 := false
  let mut checkNanoda := false
  let mut nanodaMode? : Option String := none
  let mut officialHbReport? : Option FilePath := none
  let mut lakeArgs : Array String := #[]
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--rebuild-deps" :: r =>
      rebuild := true; rest := r
    | "--serve" :: r =>
      serve := true; rest := r
    | "--stock-adapt-v3" :: r =>
      stockAdaptV3 := true; rest := r
    | "--check-nanoda" :: r =>
      checkNanoda := true; rest := r
    | "--nanoda-mode" :: mode :: r =>
      rest := ("--nanoda-mode=" ++ mode) :: r
    | "--nanoda-mode" :: [] =>
      IO.eprintln "paperlean: --nanoda-mode requires auto_repair, report_only, or off. Nothing was built."
      return 1
    | "--official-heartbeats" :: r =>
      officialHb? := some .report; rest := r
    | "--official-heartbeats-report" :: path :: r =>
      if path.isEmpty || path.startsWith "-" then
        IO.eprintln s!"paperlean: --official-heartbeats-report requires a file path (got '{path}'). Nothing was built."
        return 1
      officialHbReport? := some (FilePath.mk path); rest := r
    | "--official-heartbeats-report" :: [] =>
      IO.eprintln "paperlean: --official-heartbeats-report requires a file path. Nothing was built."
      return 1
    | a :: r =>
      if a == "--prepare" || a.startsWith "--prepare=" then
        let names := ((a.drop "--prepare=".length).toString.splitOn ",").filter (!·.isEmpty)
        if names.isEmpty then refreshRoot := true
        for n in names do
          match findPackage ws n with
          | .ok pkg =>
            if pkg.baseName == ws.root.baseName then refreshRoot := true
            else unless prepareDeps.any (·.baseName == pkg.baseName) do prepareDeps := prepareDeps.push pkg
          | .error e => IO.eprintln s!"paperlean: {e}. Nothing was built."; return 1
      else if let some mode := a.dropPrefix? "--nanoda-mode=" then
        if nanodaMode?.isSome || !["auto_repair", "report_only", "off"].contains mode.toString then
          IO.eprintln "paperlean: specify one --nanoda-mode (auto_repair, report_only, or off). Nothing was built."
          return 1
        nanodaMode? := some mode.toString
      else if let some mode := a.dropPrefix? "--official-heartbeats=" then
        match mode.toString with
        | "report" => officialHb? := some .report
        | "recheck" => officialHb? := some .recheck
        | "rebuild" => officialHb? := some .rebuild
        | "exact" => officialHb? := some .exact
        | other =>
          IO.eprintln s!"paperlean: unknown --official-heartbeats mode '{other}' (expected report, recheck, rebuild, or exact). Nothing was built."
          return 1
      else if let some path := a.dropPrefix? "--official-heartbeats-report=" then
        let pathStr := path.toString
        if pathStr.isEmpty || pathStr.startsWith "-" then
          IO.eprintln s!"paperlean: --official-heartbeats-report requires a file path (got '{pathStr}'). Nothing was built."
          return 1
        officialHbReport? := some (FilePath.mk pathStr)
      else
        lakeArgs := lakeArgs.push a
      rest := r
    | [] => pure ()
  if (checkNanoda || nanodaMode?.isSome) && !stockAdaptV3 then
    IO.eprintln "paperlean: nanoda options require --stock-adapt-v3. Nothing was built."
    return 1
  if checkNanoda && nanodaMode? == some "off" then
    IO.eprintln "paperlean: --check-nanoda conflicts with --nanoda-mode off. Nothing was built."
    return 1
  let nanodaMode := nanodaMode?.getD (if checkNanoda then "auto_repair" else "off")
  if officialHbReport?.isSome && officialHb?.isNone then
    IO.eprintln "paperlean: --official-heartbeats-report requires --official-heartbeats. Nothing was built."
    return 1
  let args := lakeArgs.toList
  let prevHbReq ← IO.getEnv "PAPERLEAN_HEARTBEATS_REQUIRED"
  if officialHb?.isSome then
    Lean.PaperLean.setEnv "PAPERLEAN_HEARTBEATS_REQUIRED" (some "1")
  try
    let (mismatches, notes) ← dependencyMismatches ws
    if !mismatches.isEmpty && !rebuild then
      IO.eprintln s!"paperlean: the dependencies do not match PaperLean {cliVersion}, which is \
        built on Lean {upstreamVersion}:\n{"\n".intercalate (mismatches.map ("  " ++ ·)).toList}\n\
        Building now would rebuild them from source. Instead, either\n\
        - run `paperlean update`, which moves the dependencies to versions for one Lean version,\n\
        - revert the dependency to a version for Lean {upstreamVersion},\n\
        - build with official Lean (`lake build`), or\n\
        - run `paperlean build --rebuild-deps` to build anyway, rebuilding them with PaperLean.\n\
        Nothing was built."
      return 1
    for n in notes do IO.println s!"Note: {n}."
    let code ← withDataInUse (dataDir ws.dir) fun
      | some why => do
        IO.println s!"PaperLean prepared data: not used: {why}; building as `lake build` does."
        spawnPlainLake ws (#["build"] ++ args.toArray)
      | none => do
        IO.println s!"PaperLean prepared data: {← dataUse ws}"
        -- (counted while the build runs, and said after it)
        let stale ← staleNote ws
        -- the packs of builds that were interrupted, which only a build that packs would remove
        BuildData.removeEnded ws.dir
        let code ← runBuild ws args buildIn serve
        let note ← IO.wait stale
        unless note.isEmpty do IO.println s!"PaperLean prepared data: {note}"
        return code
    -- what was built is packed even if the build failed in part
    let mut result := code
    if !prepareDeps.isEmpty then
      IO.println s!"Preparing {", ".intercalate (prepareDeps.map (·.prettyName)).toList} again..."
      let c ← prepare ws { packages := some prepareDeps }
      if result == 0 then result := c
    if refreshRoot then
      let c ← refresh ws
      if result == 0 then result := c
    if let some hbMode := officialHb? then
      if result == 0 then
        if hbMode == .rebuild then
          let unknowns ← Heartbeats.unknownModules ws
          if !unknowns.isEmpty then
            IO.println s!"paperlean official-heartbeats: rebuilding {unknowns.size} module(s) without heartbeat records..."
            for mod in unknowns do
              removePath mod.traceFile
              removePath mod.oleanFile
            let mut rebuildTargets : Array String := #[]
            for mod in unknowns do
              let nm := mod.name.toString
              unless rebuildTargets.contains nm do rebuildTargets := rebuildTargets.push nm
            for a in args do
              unless rebuildTargets.contains a do rebuildTargets := rebuildTargets.push a
            if args.isEmpty then
              for t in ws.root.defaultTargets do
                let nm := t.toString
                unless rebuildTargets.contains nm do rebuildTargets := rebuildTargets.push nm
            let rebuildArgs := rebuildTargets.toList
            Lean.PaperLean.setEnv "PAPERLEAN_NO_ARTIFACT_CACHE" (some "1")
            let rc ← try
              withDataInUse (dataDir ws.dir) fun
                | some _ => spawnPlainLake ws (#["build"] ++ rebuildArgs.toArray)
                | none => runBuild ws rebuildArgs buildIn serve
            finally
              Lean.PaperLean.setEnv "PAPERLEAN_NO_ARTIFACT_CACHE" none
            if rc != 0 then return rc
        let c ← try
          Heartbeats.checkWorkspace ws hbMode officialHbReport?
        catch e =>
          IO.eprintln s!"paperlean: {e}"
          pure 1
        if result == 0 then result := c
    if stockAdaptV3 && result == 0 then
      return ← StockAdaptV3.checkWorkspace ws nanodaMode
    return result
  finally
    if officialHb?.isSome then
      Lean.PaperLean.setEnv "PAPERLEAN_HEARTBEATS_REQUIRED" prevHbReq

def cacheGet (ws : Workspace) (args : List String) : LoggerIO UInt32 := do
  let cachePkgs := cachePackages ws
  if cachePkgs.size > 1 then
    IO.eprintln s!"paperlean: several packages provide a cache: \
      {", ".intercalate (cachePkgs.map (·.prettyName)).toList}; run the one you want with \
      `lake exe <package>/cache get`, then `paperlean prepare`."
    return 1
  if cachePkgs.isEmpty && args.isEmpty && !fromReservoir ws then
    IO.eprintln "paperlean: there is nothing to download: no package provides a cache, and none \
      comes from Reservoir, whose artifact cache `lake cache get` uses. Build the dependencies \
      with `lake build`, then run `paperlean prepare`."
    return 1
  let download (lakeArgs : Array String) := withDataInUse (dataDir ws.dir) (undone := "downloaded") fun
    | some why => do
      IO.println s!"paperlean: {why}; downloading as `lake` does."
      spawnPlainLake ws lakeArgs
    | none => runLake ws lakeArgs
  let code ← if h : cachePkgs.size = 1 then
      let pkg := cachePkgs[0]
      let lakeArgs := #["exe", s!"{pkg.prettyName}/cache", "get"] ++ args.toArray
      IO.println s!"Running {pkg.prettyName}'s cache: lake {" ".intercalate lakeArgs.toList}"
      download lakeArgs
    else do
      IO.println "No package provides a cache; running `lake cache get`."
      download (#["cache", "get"] ++ args.toArray)
  if code != 0 then
    IO.eprintln "paperlean: downloading failed; if nothing can be downloaded, build the dependencies \
      with `lake build`."
    return code
  prepare ws {}

/-- Runs `paperlean <args>` in the workspace of `config`, building with `buildIn` (`runBuild`); the
exit code. -/
public def cli (config : LoadConfig) (args : List String) (buildIn : BuildIn := fun _ _ => pure none) :
    LoggerIO UInt32 := do
  match args with
  | [] | ["help"] | ["--help"] | ["-h"] => IO.println usage; return 0
  | ["--version"] | ["version"] =>
    IO.println s!"PaperLean {cliVersion}"
    IO.println s!"Lean {Lean.versionString}, commit {Lean.githash}"
    IO.println s!"build {Lean.PaperLean.build}"
    return 0
  | ["install"] => install
  | "stock-adapt-v3" :: rest => StockAdaptV3.run rest
  | cmd :: rest =>
    let known := ["prepare", "build", "cache", "status", "env", "clean", "update"]
    unless known.contains cmd do
      IO.eprintln s!"paperlean: unknown command '{cmd}'\n{usage}"
      return 1
    -- (the others write packs in this process)
    if cmd == "status" || cmd == "env" || cmd == "build" && !(rest.any fun a => a == "--prepare" || a.startsWith "--prepare=") then
      usePreparedImports config.wsDir
    if cmd == "build" then HashCache.prefetch config.pkgDir
    let ws ← if cmd == "env" then
        let (ws?, log) ← (loadWorkspace config).captureLog
        for e in log.entries do
          IO.eprintln e.message
        match ws? with
        | some ws => pure ws
        | none => return 2
      else
        loadWorkspace config
    match cmd, rest with
    | "prepare", rest =>
      let mut root := false
      let mut native := true
      let mut jobs := 0
      let mut named : Option (Array Package) := none
      let mut rest := rest
      while !rest.isEmpty do
        match rest with
        | "--all" :: r => root := true; rest := r
        | "--no-native" :: r => native := false; rest := r
        | "-j" :: n :: r =>
          let some j := n.toNat? | IO.eprintln s!"paperlean: -j needs a number, not '{n}'"; return 1
          jobs := j; rest := r
        | n :: r =>
          if n.startsWith "-" then
            IO.eprintln s!"paperlean: unknown option '{n}'\n{usage}"; return 1
          match findPackage ws n with
          | .ok pkg =>
            let ps := named.getD #[]
            if pkg.baseName == ws.root.baseName then root := true
            named := some (if pkg.baseName == ws.root.baseName || ps.any (·.baseName == pkg.baseName) then ps
              else ps.push pkg)
          | .error e => IO.eprintln s!"paperlean: {e}. Nothing was changed."; return 1
          rest := r
        | [] => pure ()
      prepare ws { root, native, jobs, packages := named }
    | "build", rest => build ws rest buildIn
    | "cache", "get" :: rest => cacheGet ws rest
    | "status", [] => status ws
    | "status", ["--verify"] => status ws (verify := true)
    | "env", rest => envCmd ws rest
    | "clean", "--cache" :: rest =>
      let days? := match rest with
        | [] => some 0
        | ["--unused-for", d] => d.toNat?
        | _ => none
      let some days := days? | IO.eprintln s!"paperlean: clean --cache [--unused-for DAYS]\n{usage}"; return 1
      cleanCache (days * 86400)
    | "clean", names => clean ws names
    | "update", rest =>
      let mut pkgs := #[]
      for n in rest do
        match findPackage ws n with
        | .ok pkg => pkgs := pkgs.push pkg.baseName
        | .error e => IO.eprintln s!"paperlean: {e}. Nothing was changed."; return 1
      update ws pkgs
    | _, _ => IO.eprintln usage; return 1

end Lake.PaperLean
