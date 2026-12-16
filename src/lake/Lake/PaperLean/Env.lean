/-
Copyright (c) 2026 PaperLean contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

prelude
public import Init.System.IO
public import Lean.Data.Json.FromToJson
import Init.Data.String.Search
import Init.Data.String.TakeDrop
import Init.Meta.Defs
import Init.System.Platform
public import Lean.PaperLean.System
import Lean.PaperLean.OLeanPack
import Lean.Data.Json.Parser
import Lean.Data.Json.Printer

/-!
PaperLean's prepared data of a workspace (`paperlean prepare`), listed by `.lake/paperlean/env.json`:
the packs and native libraries of its dependency packages, which are entries of the cache that the
workspaces of a user share (`Lake.PaperLean.Cache`), each pack read through a binding of the workspace
in `.lake/paperlean/bind/`; the pack of Lean's library; an import image of these packs; and packs of
the root package. When a `paperlean` command
runs Lake (`accelerated`), Lake lets every `lean` it starts for the workspace use them through the
environment variables `LEAN_OLEAN_PACK`, `LEAN_IMPORT_IMAGE` and `PAPERLEAN_NATIVE_LIBS`
(`useWorkspaceData`), which enter neither Lake's traces nor its hashes. Plain `lake` commands do not;
any Lake reads the imports of the configuration files it elaborates from the data
(`usePreparedImports`).
-/

open System Lean

namespace Lake.PaperLean

/-- The directory of the prepared data of the workspace in `wsDir`. -/
public def dataDir (wsDir : FilePath) : FilePath := wsDir / ".lake" / "paperlean"

/-- The variables that prepared data sets. -/
public def dataVars : Array String := #["LEAN_OLEAN_PACK", "LEAN_IMPORT_IMAGE", "PAPERLEAN_NATIVE_LIBS"]

/-- The format of `env.json`. -/
public def dataFormat : Nat := 8

/-- A dependency package's pack: an entry of the cache, and the workspace's binding of it. -/
public structure PreparedPackage where
  /-- `Package.baseName`. -/
  pkg : String
  /-- The pack's entry (`pack/<name>`), relative to the cache directory; `""` for a package without
  built modules. -/
  pack : String
  /-- The binding, relative to the data directory; `""` for a package without built modules. -/
  binding : String
  deriving ToJson, FromJson, Inhabited

/-- The pack of the entry `entry` (`PreparedPackage.pack`), relative to the cache directory. -/
public def packFile (entry : String) : String := s!"{entry}/pack.paperlean"

/-- A native library of prepared data; paths relative to the cache directory. -/
public structure PreparedNative where
  /-- Its package (`Package.baseName`). -/
  pkg : String
  /-- Its entry of the cache (`native/<name>`), if it has files. -/
  entry : String := ""
  manifest : String
  lib : String
  /-- The number of modules compiled into it; none if the package has no built modules or `failed`. -/
  modules : Nat
  /-- Whether building it failed: then neither it nor the libraries of the packages that depend on
  it are used. -/
  failed : Bool := false
  /-- The modules that run in the interpreter where no plugin loads them, as they were left out of it
  or for what they hold, with the reason. Which of them a build meets only its imports can tell
  (`Lake.PaperLean.ReuseSummary.Fallbacks`). -/
  interpreted : Array (String × String) := #[]
  /-- The other modules of the package that run there likewise, as they import one that does. -/
  importers : Array String := #[]
  /-- The modules that the library does not use, with the reason, whose code Lake loads as a plugin all
  the same: they do not run in the interpreter. -/
  plugin : Array (String × String) := #[]
  /-- Its built modules in no default library that the root package's default targets do not import:
  they run in the interpreter likewise where something else imports them. -/
  others : Array String := #[]
  /-- What `packageConfig` gave when it was prepared, which all of the above holds only with. -/
  config : String := ""
  /-- If `failed`, what `nativeInputs` gave before it failed: the reason in `PreparedData.summary` is of
  that, and of `config`. -/
  inputs : String := ""
  /-- Modules that were among those above, of which that no longer holds (`keptFindings`,
  `currentFindings`): they run in the interpreter likewise, and what was found of them may no longer
  hold. -/
  outdated : Array String := #[]
  deriving ToJson, FromJson, Inhabited

/-- `env.json`: the prepared data and what it was prepared for; paths relative to the data directory,
or to the cache directory `cache` where said. -/
public structure PreparedData where
  format : Nat := dataFormat
  /-- `Lean.PaperLean.version` of the writer. -/
  paperlean : String
  /-- `Lean.PaperLean.build` of the writer; `none` in data written before it was recorded. -/
  build? : Option String := none
  /-- `Lean.githash` of the writer. -/
  githash : String
  /-- `System.Platform.target` of the writer. -/
  platform : String
  /-- The cache directory (`Cache.root?`) of the entries. -/
  cache : String := ""
  /-- The pack of Lean's library, relative to `cache`. -/
  toolchain? : Option String := none
  /-- The packs of the dependency packages, with every package they depend on, dependencies first. -/
  deps : Array PreparedPackage := #[]
  /-- The root package's packs (`root-<n>/...`), in the order in which they are read. -/
  packs : Array String := #[]
  /-- The import image of the packs of `toolchain?` and `deps`. -/
  image? : Option String := none
  /-- The packs that `image?` describes (as `imagePacks` gives them). -/
  imagePacks : Array String := #[]
  /-- Manifests of native libraries, relative to `cache`, dependencies first. -/
  native : Array String := #[]
  /-- What was prepared, for `paperlean status`. -/
  summary : Array String := #[]
  /-- The native libraries of the dependency packages, by package. -/
  libs : Array PreparedNative := #[]
  deriving ToJson, FromJson

/-- Prepared data of this build that holds nothing, of no package: what `paperlean clean` of named
packages leaves of a damaged `env.json`. -/
public def PreparedData.empty : PreparedData := {
  paperlean := Lean.PaperLean.version, build? := some Lean.PaperLean.build, githash := Lean.githash
  platform := System.Platform.target }

/-- Whether `d` holds no data. -/
public def PreparedData.isEmpty (d : PreparedData) : Bool :=
  d.packs.isEmpty && d.deps.isEmpty && d.toolchain?.isNone && d.image?.isNone && d.native.isEmpty

/-- The dependency packages (`Package.baseName`) that `d` holds data of. -/
public def PreparedData.packages (d : PreparedData) : Array String := d.deps.map (·.pkg)

/-- Why the data cannot be used by this build of PaperLean, if it cannot. -/
public def PreparedData.mismatch? (d : PreparedData) : Option String :=
  if d.format != dataFormat then some "it has a different format"
  else if d.paperlean != Lean.PaperLean.version then
    some s!"it was prepared by PaperLean {d.paperlean}, this is {Lean.PaperLean.version}"
  else if d.build? != some Lean.PaperLean.build then
    some s!"it was prepared by another build of PaperLean {d.paperlean} \
      ({d.build?.getD "unknown"}), this is {Lean.PaperLean.build}"
  else if d.githash != Lean.githash then some "it was prepared by a different build of Lean"
  else if d.platform != System.Platform.target then some s!"it was prepared on {d.platform}"
  else none

/-- The packs (and bindings) of `d` in the data directory `dir`, in the order in which Lean reads them. -/
public def PreparedData.packFiles (d : PreparedData) (dir : FilePath) : Array FilePath :=
  let inCache (f : String) : FilePath := (d.cache : FilePath) / f
  d.packs.map (fun (f : String) => dir / f) ++ (d.deps.filter (!·.binding.isEmpty)).map (dir / ·.binding) ++
    d.toolchain?.toArray.map inCache

/-- The values of `dataVars` for the data in `dir`. -/
public def PreparedData.vars (d : PreparedData) (dir : FilePath) : Array (String × String) :=
  let list (fs : Array FilePath) := String.intercalate ":" (fs.map (·.toString)).toList
  let packs := d.packFiles dir
  let vars := if packs.isEmpty then #[] else #[("LEAN_OLEAN_PACK", list packs)]
  let vars := match d.image? with
    | some image => if packs.isEmpty then vars else vars.push ("LEAN_IMPORT_IMAGE", (dir / image).toString)
    | none => vars
  if d.native.isEmpty then vars else
    vars.push ("PAPERLEAN_NATIVE_LIBS", list (d.native.map fun (f : String) => (d.cache : FilePath) / f))

/-- Whether `name` is that of a directory that `paperlean prepare` writes in the data directory:
`bind`, or `image-<n>` or `root-<n>` for a number `n` (and `deps-<n>` and `native-<n>`, which earlier
versions wrote). -/
public def isDataDirName (name : String) : Bool :=
  name == "bind" || ["deps-", "root-", "native-", "image-"].any fun p =>
    (name.dropPrefix? p).any fun n => !n.isEmpty && n.all Char.isDigit

/-- Whether `p`, a path of `env.json` relative to the data directory, is one that `paperlean prepare`
writes: a file in one of its directories (`isDataDirName`), so that it stays inside it. -/
public def isDataPath (p : String) : Bool :=
  match p.split '/' |>.toStringList with
  | [d, f] => isDataDirName d && !f.isEmpty && f != "." && f != ".." && !f.contains '\\'
  | _ => false

/-- Whether `p`, a path of `env.json` relative to the cache, is one of the cache: below a directory of
it, without `.` or `..` components. -/
public def isCachePath (p : String) : Bool :=
  let parts := p.split '/' |>.toStringList
  parts.length ≥ 2 && parts.all fun c => !c.isEmpty && c != "." && c != ".." && !c.contains '\\'

/-- `d` if every path that it holds is one that `paperlean prepare` writes: in the data directory
(`isDataPath`), or in the cache (`isCachePath`), which is absolute; otherwise it is damaged. -/
def PreparedData.checkPaths (d : PreparedData) : Except String PreparedData := do
  -- (a library without modules has no files)
  let libPaths := d.libs.flatMap fun l =>
    #[l.manifest, l.lib, l.entry].filter (l.modules > 0 || !·.isEmpty)
  for p in d.packs ++ d.image?.toArray ++ (d.deps.map (·.binding)).filter (!·.isEmpty) do
    unless isDataPath p do throw s!"'{p}' is not a path of prepared data"
  for p in d.toolchain?.toArray ++ (d.deps.map (·.pack)).filter (!·.isEmpty) ++ d.native ++ libPaths do
    unless isCachePath p do throw s!"'{p}' is not a path of the cache"
  unless d.isEmpty || (d.cache : FilePath).isAbsolute do throw s!"'{d.cache}' is not an absolute path"
  return d

/-- The first line of `e`, without the line that names the file. -/
def firstLine (e : IO.Error) : String :=
  ((toString e).split '\n' |>.toStringList).headD ""

/-- Whether `p` is a FIFO or another special file, which only damage puts at a side file: opening it
may never return. -/
public def isSpecialFile (p : FilePath) : BaseIO Bool := do
  match ← p.metadata.toBaseIO with
  | .ok md => return md.type == .other
  | .error _ => return false

/-- The workspace's `env.json`, if any: its text, or why it cannot be read as text. This is what a
command that read the prepared data before taking its lock (`withDataLock`) compares to make sure that
no other command changed it meanwhile. (Read in one go: another command may delete it at any time.) -/
public def preparedDataText (wsDir : FilePath) : BaseIO (Option (Except String String)) := do
  let file := dataDir wsDir / "env.json"
  if ← isSpecialFile file then return some (.error "it is not a regular file")
  match ← (IO.FS.readBinFile file).toBaseIO with
  | .ok bytes => return some ((String.fromUTF8? bytes).elim (.error "it is not UTF-8 text") .ok)
  | .error (.noFileOrDirectory ..) => return none
  | .error e => return some (.error s!"it cannot be read ({firstLine e})")

/-- The prepared data that `text?`, the `env.json` of the workspace in `wsDir` as `preparedDataText`
reads it, describes: an error if it is damaged, like one that cannot be read. -/
public def parsePreparedData (wsDir : FilePath) (text? : Option (Except String String)) :
    Option (Except String PreparedData) :=
  text?.map fun text =>
    (text >>= Json.parse >>= fromJson? >>= PreparedData.checkPaths).mapError
      (s!"{dataDir wsDir / "env.json"} is damaged: {·}")

/-- The prepared data of the workspace in `wsDir`: `none` if there is none, an error if `env.json`
is damaged or cannot be read. -/
public def readPreparedData (wsDir : FilePath) : BaseIO (Option (Except String PreparedData)) :=
  return parsePreparedData wsDir (← preparedDataText wsDir)

/-- Writes `env.json` to `file`. -/
public def PreparedData.write (d : PreparedData) (file : FilePath) : IO Unit :=
  IO.FS.writeFile file ((toJson d).pretty ++ "\n")

/-- Deletes whatever is at `p`, if anything; a symbolic link is removed itself. -/
public def removePath (p : FilePath) : IO Unit := do
  let .ok md ← p.symlinkMetadata.toBaseIO | return
  if md.type == .dir then IO.FS.removeDirAll p else IO.FS.removeFile p

/-- Whether `p` itself is a directory, rather than a symbolic link to one. -/
public def isRealDirectory (p : FilePath) : BaseIO Bool := do
  match ← p.symlinkMetadata.toBaseIO with
  | .ok md => return md.type == .dir
  | .error _ => return false

/-- Creates `p` as a directory, removing a file or symbolic link at its name, but not
following a symbolic link. -/
public def ensureRealDirectory (p : FilePath) : IO Unit := do
  match ← p.symlinkMetadata.toBaseIO with
  | .ok md => unless md.type == .dir do removePath p
  | .error _ => pure ()
  IO.FS.createDirAll p

/-- Makes `d` the `env.json` of the data directory `dir`, replacing the one there whatever it is:
written to a temporary file and renamed into place, so that readers see either. -/
public def PreparedData.install (d : PreparedData) (dir : FilePath) : IO Unit := do
  let tmp := dir / "env.json.tmp"
  let target := dir / "env.json"
  removePath tmp
  d.write tmp
  -- (a file cannot be renamed over a real directory, which a damaged `env.json` may be; a
  -- symbolic link is replaced itself, and its target must be left alone)
  if let .ok md ← target.symlinkMetadata.toBaseIO then
    if md.type == .dir then IO.FS.removeDirAll target
    else if md.type == .symlink && (← target.isDir) then IO.FS.removeFile target
  IO.FS.rename tmp target

/-- The free disk space of `dir` in bytes; `PAPERLEAN_FREE_SPACE`, if set, replaces it, for tests. -/
public def availableSpace (dir : FilePath) : IO Nat := do
  match (← IO.getEnv "PAPERLEAN_FREE_SPACE").bind String.toNat? with
  | some n => return n
  | none => Lean.PaperLean.freeSpace dir.toString

/-- Distinguishes immutable resources of overlapping runs in the same process. -/
public def freshGeneration : BaseIO Nat := Lean.PaperLean.nextFileGeneration

-- The handle's scope ends before its caller may rename or remove the temporary.
def fillNew (file : FilePath) (write : IO.FS.Handle → IO Unit) :
    IO (Option (Except IO.Error Unit)) := do
  let h ← try IO.FS.Handle.mk file .writeNew catch
    | .alreadyExists .. => return none
    | err => throw err
  return some (← (do write h; h.flush).toBaseIO)

/-- Write a new file exclusively. A collision leaves the existing file alone; a failed
write removes only the file created by this invocation. -/
public def writeNewFile (file : FilePath) (write : IO.FS.Handle → IO Unit) : IO Bool := do
  let some written ← fillNew file write | return false
  if let .error err := written then
    discard <| (IO.FS.removeFile file).toBaseIO
    throw err
  return true

public partial def writeSibling (file : FilePath) (pid : UInt32) (write : IO.FS.Handle → IO Unit) :
    IO FilePath := do
  let tmp := file.addExtension s!"tmp.{pid}-{← freshGeneration}"
  if ← writeNewFile tmp write then return tmp
  writeSibling file pid write

/-- Atomically replace a file after its new contents have been flushed and closed. The
optional directory repair applies only to a real directory at the destination. -/
public def publishFile (file : FilePath) (write : IO.FS.Handle → IO Unit) (replaceDir := false) :
    IO Unit := do
  let tmp ← writeSibling file (← IO.Process.getPID) write
  let move : IO Unit := do
    try IO.FS.rename tmp file catch err =>
      unless replaceDir do throw err
      if let .ok md ← file.symlinkMetadata.toBaseIO then
        if md.type == .dir then discard <| (IO.FS.removeDirAll file).toBaseIO
      -- A concurrent publisher may already have removed the directory.
      IO.FS.rename tmp file
  if let .error err ← move.toBaseIO then
    discard <| (IO.FS.removeFile tmp).toBaseIO
    throw err

/-- Publish a complete side file, replacing a damaged directory when possible. -/
public def writeSideFile (file : FilePath) (text : String) : BaseIO Bool := do
  return (← (publishFile file (·.putStr text) (replaceDir := true)).toBaseIO).isOk

/-- The PID in a legacy PID-only name or a current PID-generation name. -/
public def writerPid? (name : String) : Option UInt32 := do
  let pid ← match name.split '-' |>.toStringList with
    | [pid] => pid.toNat?
    | [pid, gen] => gen.toNat? *> pid.toNat?
    | _ => none
  guard (pid > 0 && pid ≤ UInt32.size - 1)
  return pid.toUInt32

/-- Removes this file’s abandoned temporary writers (including pre-generation names). -/
public def removeStaleTemps (file : FilePath) : BaseIO Unit := do
  let some dir := file.parent | return
  let some name := file.fileName | return
  let .ok entries ← dir.readDir.toBaseIO | return
  for e in entries do
    if let some pid := (e.fileName.dropPrefix? s!"{name}.tmp.").bind (writerPid? ·.toString) then
      unless ← Lean.PaperLean.processAlive pid do
        discard <| (IO.FS.removeFile e.path).toBaseIO

/-- Set by the `paperlean` commands for the Lake they run: only then does Lake use prepared data and
pack the modules of a build (`Lake.PaperLean.BuildData`). -/
public def acceleratedVar : String := "PAPERLEAN_ACCELERATE"

/-- Whether this Lake runs for a `paperlean` command (`acceleratedVar`). -/
public def accelerated : BaseIO Bool :=
  return (← IO.getEnv acceleratedVar) == some "1"

/-- Set with `dataVars` to the data directory whose data they are, so that processes started
later, which inherit them, can tell them from variables the user set. -/
public def dataMarker : String := "PAPERLEAN_DATA"

/-- Identity digest of the active prepared data, exposed by `paperlean env` so tools can key
their caches on it. -/
public def dataIdVar : String := "PAPERLEAN_DATA_ID"

/-- Whether the user set any of `dataVars` (not prepared data); then prepared data is not used, so
that explicit and prepared values do not mix (an image describes its own pack). -/
public def explicitDataVars : BaseIO Bool := do
  if (← IO.getEnv dataMarker).isSome then return false
  dataVars.anyM fun v => return (← IO.getEnv v).isSome

/-- The values that `applyWorkspaceData` gives `dataVars` and `dataMarker` (`none`: unset). -/
public def workspaceDataVars (wsDir : FilePath) : BaseIO (Array (String × Option String)) := do
  let dir := dataDir wsDir
  let vars := match ← readPreparedData wsDir with
    | some (.ok d) => if d.mismatch?.isNone then d.vars dir else #[]
    | _ => #[]
  return dataVars.map (fun name => (name, (vars.find? (·.1 == name)).map (·.2))) |>.push
    (dataMarker, if vars.isEmpty then none else some dir.toString)

/--
Lets every `lean` that Lake starts for the workspace in `wsDir` use its prepared data, if Lake runs
for a `paperlean` command (`accelerated`), the user set none of `dataVars` and the data is for this
build: sets them in this process, which the processes Lake starts inherit (prepared data of another
workspace that they were set to is replaced). Says nothing; `paperlean status` and `paperlean build`
report.
-/
public def applyWorkspaceData (wsDir : FilePath) : BaseIO Unit := do
  for (name, value) in ← workspaceDataVars wsDir do
    Lean.PaperLean.setEnv name value

/-- `applyWorkspaceData`, unless a later command must not replace variables that the user set. -/
public def useWorkspaceData (wsDir : FilePath) : BaseIO Unit := do
  unless ← accelerated do return
  if ← explicitDataVars then return
  if (← IO.getEnv dataMarker) == some (dataDir wsDir).toString then return
  applyWorkspaceData wsDir

/--
Has this process read its own imports (those of the configuration files that loading the workspace in
`wsDir` elaborates) from the workspace's packs, among them the pack of Lean's library, and its import
image, if none of `dataVars` is set and the data is for this build (`OLeanPack.useForProcess`): no
other process inherits that, and every packed file is checked against its identity before it is
served, as for any `lean`. Only for a process that writes no pack: it would map the new pack where the
data is mapped.
-/
public def usePreparedImports (wsDir : FilePath) : BaseIO Unit := do
  if (← IO.getEnv dataMarker).isSome || (← dataVars.anyM fun v => return (← IO.getEnv v).isSome) then
    return
  let some (.ok d) ← readPreparedData wsDir | return
  if d.mismatch?.isSome then return
  let some toolchain := d.toolchain? | return
  unless (← Lean.PaperLean.OLeanPack.whyIgnored ((d.cache : FilePath) / toolchain).toString).isEmpty do return
  let vars := d.vars (dataDir wsDir)
  Lean.PaperLean.OLeanPack.useForProcess ((vars.find? (·.1 == "LEAN_OLEAN_PACK")).map (·.2) |>.getD "")
    ((vars.find? (·.1 == "LEAN_IMPORT_IMAGE")).map (·.2) |>.getD "")

/-- The file whose lock guards the prepared data in `dir`, a side file
(`.lake/paperlean-lock.paperlean`). It lies next to `dir`, so that deleting the data leaves it, and it
is never deleted: a process that opened it while another deleted it would otherwise lock a file that
a third could no longer see. -/
public def dataLockFile (dir : FilePath) : FilePath :=
  dir.withFileName s!"{dir.fileName.getD "paperlean"}-lock.paperlean"

/-- The build marker, a side file next to `dataLockFile dir` (`.lake/paperlean-lock-build.paperlean`),
never deleted either. Every build (`withDataInUse`) holds it shared exactly while it holds the data's
lock shared; nothing else locks it but the probe of `withDataLock`, which tells a build from a command
that changes the data by it. -/
public def dataBuildLockFile (dir : FilePath) : FilePath :=
  dir.withFileName s!"{dir.fileName.getD "paperlean"}-lock-build.paperlean"

/-- The gate, a side file next to `dataLockFile dir` (`.lake/paperlean-lock-gate.paperlean`), never
deleted either. It is held exclusively, for the moment each takes, around every taking and releasing of
the data's lock and of the build marker, and around the probe of `withDataLock`: the probe then sees the
holders as they are, not as they were a moment before (two separate probes, without it, named a build
when the holder had been another command that ended between them). -/
public def dataGateFile (dir : FilePath) : FilePath :=
  dir.withFileName s!"{dir.fileName.getD "paperlean"}-lock-gate.paperlean"

/-- Opens the file `lock`, which `withDataLock` and `withDataInUse` lock. -/
def openDataLock (lock : FilePath) : IO IO.FS.Handle := do
  if ← isSpecialFile lock then throw <| IO.userError "it is not a regular file"
  if let some parent := lock.parent then IO.FS.createDirAll parent
  -- created if missing, then opened to read and write (`r+`: never truncates): on NFS, where `flock` is emulated
  -- by byte-range locks, the shared lock of `withDataInUse` needs a readable descriptor and the exclusive one a
  -- writable descriptor (EBADF otherwise: a write-only `.append` handle failed `lake paperlean build` on NFS)
  unless ← lock.pathExists do
    try discard <| IO.FS.Handle.mk lock .writeNew catch
      | .alreadyExists .. => pure ()
      | e => throw e
  if ← isSpecialFile lock then throw <| IO.userError "it is not a regular file"
  IO.FS.Handle.mk lock .readWrite

/-- Runs `act` holding the gate `gate` (`dataGateFile`), which every process holds only for a moment. -/
def withGate (gate : IO.FS.Handle) (act : IO α) : IO α := do
  gate.lock (exclusive := true)
  try act finally gate.unlock

/--
Runs `act` holding the exclusive lock of the prepared data in `dir` (an operating-system lock on
`dataLockFile dir`, released when the process ends). If another process holds it, exclusively or as
a build does (`withDataInUse`), refuses at once (`paperlean` commands of a workspace do not wait for
each other), naming which: under the gate (`dataGateFile`), a build holds the build marker
(`dataBuildLockFile`) exactly while it holds the data's lock, so a held marker means a build, a free
one another command. So does a lock file that cannot be opened: these commands change the data, which
the lock must protect from a build.
-/
public def withDataLock [Monad m] [MonadFinally m] [MonadLiftT IO m] (dir : FilePath) (act : m α) : m α := do
  let open' (f : FilePath) : IO IO.FS.Handle := do
    try openDataLock f catch e =>
      throw <| IO.userError s!"cannot open {f}: {firstLine e}. If it is damaged, delete it. Nothing \
        was changed."
  let acquire : IO (IO.FS.Handle × IO.FS.Handle) := do
    let h ← open' (dataLockFile dir)
    let marker ← open' (dataBuildLockFile dir)
    let gate ← open' (dataGateFile dir)
    withGate gate do
      unless ← h.tryLock (exclusive := true) do
        if ← marker.tryLock (exclusive := true) then
          marker.unlock
          throw <| IO.userError s!"another paperlean command is changing the prepared data in {dir}; \
            wait for it to finish. Nothing was changed."
        throw <| IO.userError s!"a paperlean build is using the prepared data in {dir}; run this \
          command after it. Nothing was changed."
    return (h, gate)
  let (h, gate) ← liftM (m := IO) acquire
  try act finally liftM (m := IO) (withGate gate h.unlock)

/-- Runs `act`, a Lake that uses the prepared data in `dir` (a build or a download), holding a shared
lock of it, so that no command changes or deletes the data meanwhile (`withDataLock`), and the build
marker (`dataBuildLockFile`) shared as long, taking and releasing both under the gate (`dataGateFile`).
Refuses at once if a command is changing it, saying that `undone` (e.g. "built") was not. If a lock
file cannot be opened, as in a project that is read-only, `act` gets why, and must not use the data. -/
public def withDataInUse [Monad m] [MonadFinally m] [MonadLiftT IO m] (dir : FilePath)
    (act : Option String → m α) (undone := "built") : m α := do
  let acquire : IO (Except String (IO.FS.Handle × IO.FS.Handle × IO.FS.Handle)) := do
    let open' (f : FilePath) : IO (Except String IO.FS.Handle) := do
      try return .ok (← openDataLock f) catch e => return .error s!"{f} cannot be opened: {firstLine e}"
    let h ← match ← open' (dataLockFile dir) with | .ok h => pure h | .error why => return .error why
    let marker ← match ← open' (dataBuildLockFile dir) with | .ok h => pure h | .error why => return .error why
    let gate ← match ← open' (dataGateFile dir) with | .ok h => pure h | .error why => return .error why
    withGate gate do
      unless ← h.tryLock (exclusive := false) do
        throw <| IO.userError s!"another paperlean command is changing the prepared data in {dir}; \
          wait for it to finish. Nothing was {undone}."
      -- only the probe of `withDataLock` locks the marker exclusively, and only under the gate: free now
      marker.lock (exclusive := false)
    return .ok (h, marker, gate)
  match ← liftM (m := IO) acquire with
  | .ok (h, marker, gate) =>
    try act none finally liftM (m := IO) (withGate gate do marker.unlock; h.unlock)
  | .error why => act (some why)

end Lake.PaperLean
