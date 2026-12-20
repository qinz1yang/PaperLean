/-
Copyright (c) 2026 PaperLean contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

prelude
import Init
public import Lake.Config.Workspace
public import Lake.Config.Module
import Lake.Build.Common
import Lake.PaperLean.Env
import Lake.PaperLean.Native
import Lake.PaperLean.Prepare
import Lean.PaperLean.OLeanPack
import Lean.PaperLean.System
import Lean.Data.Json.Parser
import Lean.Data.Json.Printer
import Lean.Elab.ParseImportsFast
import Lean.Environment
import Lean.Setup
import Std.Data.HashSet.Basic

/-!
Official-heartbeat checking (`paperlean build --official-heartbeats`):
- `lean` records per-declaration heartbeat intervals under
  `<ws>/.lake/paperlean-heartbeats.paperlean/<mod>-<depHash>.json` when invoked by `paperlean build`.
- In empirical screening mode (`report`, `recheck`, `rebuild` with `thresholdPermille > 0`),
  declarations whose recorded heartbeats exceed the empirically calibrated fraction of their
  effective `maxHeartbeats` limit, or whose `maxHeartbeats` was lowered below Lean's default
  (200,000), are flagged and re-checked with a verified official Lean compiler (reading PaperLean's
  `.olean` files without rebuilding dependencies). Unflagged modules are reported as
  `"below_threshold"` (`verification: "estimated"`), distinct from `"official_passed"`
  (`verification: "official"`).
- In exact mode (`--official-heartbeats=exact` or `PAPERLEAN_HEARTBEAT_THRESHOLD_PERMILLE=0`),
  every built module is checked with verified official Lean independently of whether its record
  contains any flagged declaration (including empty records, unlimited `maxHeartbeats 0` intervals,
  and modules without records).
- The official child process runs in an environment constructed strictly from the verified official
  toolchain prefix (`LEAN_SYSROOT`, `LEAN_PATH`, `PATH`, and `LD_LIBRARY_PATH`/`DYLD_LIBRARY_PATH`),
  never inheriting PaperLean's runtime library path or standard library.
- Official verdicts (`format: 9`) are bound to the verified official compiler's identity (binary +
  core shared libraries), the module's `(traceHash, oleanHash)`, an invocation digest covering the
  effective child environment digest (without persisting raw values), current source bytes, the
  complete transitive import closure resolved via Lean's header parser and `.olean` metadata across
  workspace, `LEAN_PATH`, and official sysroot (failing closed without caching when any direct or
  transitive import cannot be resolved), current import-artifact/plugin/dynlib bytes, effective
  `ModuleSetup`, and `leanArgs`/`weakLeanArgs`, plus kernel-observed external elaboration inputs
  (including content hash, symlink targets, and stat metadata) verified stable between pre-read
  syscall entry and post-exit (declining cache publication/reuse whenever external inputs change or
  cannot be established). Cached under
  `<ws>/.lake/paperlean-heartbeats.paperlean/<mod>-<depHash>.verdict.json`.
- Lake traces (including `synthetic: true` artifact-cache restores) do not prove which compiler
  produced an artifact; modules without a matching PaperLean heartbeat record are conservatively
  reported as `"unknown"` unless checked with `=recheck` / `=exact` or rebuilt with `=rebuild`.
-/

open System Lean

namespace Lake.PaperLean.Heartbeats

/-- Empirically calibrated flagging threshold in permille (parts per 1000 of `maxHeartbeats`).
Calibrated across Mathlib v4.36.0 (131,557 matched declarations across 8,710 jointly passing
modules; 3 non-OK profiled comparisons and 9,884 unmatched official declarations documented in
LEDGER): official/PaperLean ratio p50=1.32, p99=1.66, max=2.90 overall (max=1.99 for >= 20k hb).
250 permille (25% of `maxHeartbeats`, 4.0x empirical bound) is an empirical screening threshold;
use `--official-heartbeats=exact` (or `PAPERLEAN_HEARTBEAT_THRESHOLD_PERMILLE=0`) to verify every
module with official Lean. -/
public def defaultThresholdPermille : Nat := 250

/-- Default Lean `maxHeartbeats` in raw allocation units (200,000 * 1,000).
Declarations whose effective `maxHeartbeats` is lowered below this default are conservatively
flagged for official re-check because native pre-evaluation can make PaperLean's count very small
even when official Lean's IR interpreter exceeds a tight custom budget. -/
public def defaultMaxHeartbeatsRaw : Nat := 200000000

/-- Current cached official verdict schema version (bumped to 9 to bind effective child environment
digests without persisting raw values, observed file stat metadata, and pre-read/post-exit version
stability across official checks). -/
public def verdictFormatVersion : Nat := 9

/-- Current machine-readable report schema version. -/
public def reportFormatVersion : Nat := 3

public inductive CheckMode where
  | report
  | recheck
  | rebuild
  | exact
  deriving BEq, Inhabited

public structure DeclHeartbeat where
  name : String
  line : Nat
  col : Nat := 0
  endLine : Nat := 0
  endCol : Nat := 0
  start : Nat
  «end» : Nat
  used : Nat
  max : Nat
  deriving ToJson, FromJson, Inhabited

public structure ModuleHeartbeatRecord where
  format : Nat := 1
  module : String
  traceHash : String
  paperlean : String := ""
  build : String := ""
  githash : String := ""
  decls : Array DeclHeartbeat := #[]
  deriving ToJson, FromJson, Inhabited

public structure OfficialDiagnostic where
  severity : String
  posLine : Nat := 0
  posCol : Nat := 0
  data : String
  isHeartbeatTimeout : Bool := false
  deriving ToJson, FromJson, Inhabited

public structure OfficialCompiler where
  path : FilePath
  sysroot : FilePath
  sharedLibPath : System.SearchPath
  version : String
  githash : String
  compilerId : String
  deriving Inhabited

public structure ObservedInput where
  path : String
  kind : String
  hash : String := ""
  linkTarget : String := ""
  metadata : String := ""
  deriving ToJson, FromJson, Inhabited

public structure OfficialVerdict where
  format : Nat := verdictFormatVersion
  module : String
  traceHash : String
  oleanHash : String := ""
  invocationId : String := ""
  officialToolchain : String
  officialVersion : String
  officialGithash : String
  officialCompilerId : String
  exitCode : Nat
  passed : Bool
  diagnostics : Array OfficialDiagnostic := #[]
  observedInputsTracked : Bool := false
  observedInputs : Array ObservedInput := #[]
  deriving ToJson, FromJson, Inhabited

public structure FlaggedDeclReport where
  name : String
  line : Nat
  col : Nat := 0
  endLine : Nat
  endCol : Nat := 0
  used : Nat
  max : Nat
  reason : String
  officialStatus : String
  officialDiagnostics : Array OfficialDiagnostic := #[]
  deriving ToJson, FromJson, Inhabited

public structure ModuleReport where
  module : String
  isDependency : Bool := false
  traceHash : String := ""
  status : String
  verification : String := "none"
  recordedDecls : Option Nat := none
  cached : Bool := false
  flaggedDecls : Array FlaggedDeclReport := #[]
  officialExitCode : Option Nat := none
  officialCompilerId : Option String := none
  officialDiagnostics : Array OfficialDiagnostic := #[]
  deriving ToJson, FromJson, Inhabited

public structure ReportSummary where
  checked : Nat := 0
  belowThreshold : Nat := 0
  flagged : Nat := 0
  officialChecked : Nat := 0
  officialPassed : Nat := 0
  officialFailed : Nat := 0
  cached : Nat := 0
  unknown : Nat := 0
  deriving ToJson, FromJson, Inhabited

public structure HeartbeatReport where
  format : Nat := reportFormatVersion
  mode : String := "empirical"
  thresholdPermille : Nat
  officialToolchain : String
  officialCompilerId : Option String := none
  summary : ReportSummary
  modules : Array ModuleReport
  deriving ToJson, FromJson, Inhabited

/-- Directory holding per-module heartbeat records and cached official verdicts. -/
public def heartbeatsDir (wsDir : FilePath) : FilePath :=
  wsDir / ".lake" / "paperlean-heartbeats.paperlean"

/-- Path of the heartbeat record file for `modName` and exact Lake `traceHash` (hex). -/
public def recordFile (wsDir : FilePath) (modName : Name) (traceHash : String) : FilePath :=
  heartbeatsDir wsDir / s!"{modName}-{traceHash}.json"

/-- Path of the cached official-check verdict for `modName` and exact Lake `traceHash` (hex). -/
public def verdictFile (wsDir : FilePath) (modName : Name) (traceHash : String) : FilePath :=
  heartbeatsDir wsDir / s!"{modName}-{traceHash}.verdict.json"

/-- Default machine-readable report path. -/
public def defaultReportFile (wsDir : FilePath) : FilePath :=
  heartbeatsDir wsDir / "official-heartbeats.json"

/-- Upstream Lean release version that this PaperLean corresponds to (e.g. `4.36.0`). -/
def upstreamLeanVersion : String :=
  match Lean.PaperLean.version.splitOn "-lean" with
  | [_, v] => v
  | _ => Lean.versionString

/-- Official elan toolchain spec (e.g. `leanprover/lean4:v4.36.0`). -/
public def officialToolchainSpec : String :=
  s!"leanprover/lean4:v{upstreamLeanVersion}"

/-- PaperLean environment variables always cleared when invoking official Lean. -/
def paperleanEnvVars : Array String :=
  dataVars ++ #[dataMarker, dataIdVar, acceleratedVar,
    "PAPERLEAN_HEARTBEATS", "PAPERLEAN_HEARTBEATS_FILE", "PAPERLEAN_HEARTBEATS_KEY",
    "PAPERLEAN_REUSE_STATS", "PAPERLEAN_NATIVE_STATS",
    "PAPERLEAN_WARNINGS", "PAPERLEAN_ROOT_PACKAGE"]

/-- Toolchain environment variables cleared before constructing the official child environment. -/
def toolchainEnvVars : Array String :=
  #["LEAN", "LEAN_SYSROOT", "LEAN_PATH", "LEAN_SRC_PATH", "LEAN_GITHASH",
    "LEAN_AR", "LEAN_CC", "LAKE", "LAKE_HOME", "ELAN_TOOLCHAIN"]

/-- Clean environment for initial discovery (`--print-prefix`), clearing PaperLean, Lean/Lake
toolchain variables, and dynamic-loader library search paths so the candidate executable resolves
its own runtime rather than PaperLean's. -/
def clearedOfficialEnv : Array (String × Option String) :=
  let base := (paperleanEnvVars ++ toolchainEnvVars).map fun k => (k, none)
  if Platform.isWindows then base
  else base.push (sharedLibPathEnvVar, none)

/-- Shared library search path of an official Lean installation rooted at `sysroot`. -/
def officialSharedLibs (sysroot : FilePath) : System.SearchPath :=
  if Platform.isWindows then [sysroot / "bin"]
  else [sysroot / "lib" / "lean", sysroot / "lib"]

/-- Environment built strictly from the candidate official Lean `sysroot` for verification probes. -/
def officialProbeEnv (realBin sysroot : FilePath) : Array (String × Option String) :=
  let env := clearedOfficialEnv ++ #[
    ("LEAN", some realBin.toString),
    ("LEAN_SYSROOT", some sysroot.toString),
    ("LEAN_PATH", some (sysroot / "lib" / "lean").toString)
  ]
  if Platform.isWindows then env
  else env.push (sharedLibPathEnvVar, some (officialSharedLibs sysroot).toString)

def canonPathStr (p : FilePath) : IO String := do
  match ← (IO.FS.realPath p).toBaseIO with
  | .ok r => return r.normalize.toString
  | .error _ => return p.normalize.toString

def isSameOrUnder (path pfx : String) : Bool :=
  if pfx.isEmpty then false
  else path == pfx || path.startsWith (pfx ++ FilePath.pathSeparator.toString)

def filterOutPrefixes (paths : System.SearchPath) (prefixes : Array String) : IO System.SearchPath := do
  let mut out : Array FilePath := #[]
  for p in paths do
    let raw := p.normalize.toString
    let can ← canonPathStr p
    unless prefixes.any (fun pfx => isSameOrUnder raw pfx || isSameOrUnder can pfx) do
      out := out.push p
  return out.toList

/-- Constructs the official Lean recheck child environment strictly from the verified official
toolchain `compiler.sysroot`, adding only workspace package paths and filtering PaperLean's own
installation directories out of inherited `PATH` and shared-library search paths. -/
def officialChildEnv (ws : Workspace) (compiler : OfficialCompiler) :
    IO (Array (String × Option String)) := do
  let plRaw1 := ws.lakeEnv.lean.sysroot.normalize.toString
  let plCan1 ← canonPathStr ws.lakeEnv.lean.sysroot
  let plRaw2 := ws.lakeEnv.lake.home.normalize.toString
  let plCan2 ← canonPathStr ws.lakeEnv.lake.home
  let plPrefixes := #[plRaw1, plCan1, plRaw2, plCan2].filter (!·.isEmpty)
  let initShLib ← filterOutPrefixes ws.lakeEnv.initSharedLibPath plPrefixes
  let initPath ← filterOutPrefixes ws.lakeEnv.initPath plPrefixes
  let officialLibDir := compiler.sysroot / "lib" / "lean"
  let officialSrcDir := compiler.sysroot / "src" / "lean"
  let officialBinDir := compiler.sysroot / "bin"
  let leanPath : System.SearchPath := ws.leanPath ++ [officialLibDir]
  let leanSrcPath : System.SearchPath := ws.leanSrcPath ++ [officialSrcDir]
  let childPath : System.SearchPath :=
    if Platform.isWindows then
      officialBinDir :: ws.binPath ++ ws.sharedLibPath ++ initPath
    else
      officialBinDir :: ws.binPath ++ initPath
  let childShLib : System.SearchPath := compiler.sharedLibPath ++ ws.sharedLibPath ++ initShLib
  let officialClang := leanCcExe compiler.sysroot
  let leanCc? ← if ← officialClang.pathExists then pure (some officialClang.toString) else pure none
  let env := clearedOfficialEnv ++ #[
    ("LEAN", some compiler.path.toString),
    ("LEAN_SYSROOT", some compiler.sysroot.toString),
    ("LEAN_GITHASH", some compiler.githash),
    ("LAKE", some (officialBinDir / lakeExe).toString),
    ("LAKE_HOME", some compiler.sysroot.toString),
    ("LEAN_AR", some (leanArExe compiler.sysroot).toString),
    ("LEAN_CC", leanCc?),
    ("LEAN_PATH", some leanPath.toString),
    ("LEAN_SRC_PATH", some leanSrcPath.toString),
    ("PATH", some childPath.toString)
  ]
  if Platform.isWindows then
    return env
  else
    return env.push (sharedLibPathEnvVar, some childShLib.toString)

/-- Runs `cmd` with `args` and feeds `input` on stdin, returning `(exitCode, stdout, stderr)`. -/
def runWithStdin (cmd : String) (args : Array String) (input : String)
    (env : Array (String × Option String)) : IO (UInt32 × String × String) := do
  let child ← IO.Process.spawn {
    cmd, args, env
    stdin := .piped, stdout := .piped, stderr := .piped
  }
  let (stdin, child) ← child.takeStdin
  stdin.putStr input
  stdin.flush
  let outTask ← IO.asTask child.stdout.readToEnd Task.Priority.dedicated
  let err ← child.stderr.readToEnd
  let rc ← child.wait
  let out ← IO.ofExcept outTask.get
  return (rc, out, err)

/-- Locates the candidate official Lean binary from `PAPERLEAN_OFFICIAL_LEAN` or elan. -/
public def findOfficialLean : IO FilePath := do
  if let some explicit ← IO.getEnv "PAPERLEAN_OFFICIAL_LEAN" then
    let p : FilePath := explicit
    if ← p.pathExists then return p
    throw <| IO.userError s!"PAPERLEAN_OFFICIAL_LEAN '{explicit}' does not exist"
  let elanHome ← match ← IO.getEnv "ELAN_HOME" with
    | some h => pure (FilePath.mk h)
    | none =>
      match ← IO.getEnv "HOME" with
      | some h => pure (FilePath.mk h / ".elan")
      | none => throw <| IO.userError s!"cannot locate official Lean toolchain {officialToolchainSpec}: neither ELAN_HOME nor HOME is set"
  let dirName := s!"leanprover--lean4---v{upstreamLeanVersion}"
  let leanBin := elanHome / "toolchains" / dirName / "bin" / "lean"
  if ← leanBin.pathExists then return leanBin
  throw <| IO.userError s!"official Lean toolchain {officialToolchainSpec} is not installed (expected {leanBin}).\nInstall it with:\n  elan toolchain install {officialToolchainSpec}"

/-- Verifies that `bin` is genuinely an official Lean compiler matching `upstreamLeanVersion` and
`Lean.githash` (and NOT PaperLean or a stub script), returning its verified cryptographic identity
and official prefix. All probes run in an environment isolated from PaperLean's runtime. -/
public def verifyOfficialLean (bin : FilePath) : IO OfficialCompiler := do
  let realBin ← IO.FS.realPath bin
  let pfxOut ← IO.Process.output {
    cmd := realBin.toString, args := #["--print-prefix"], env := clearedOfficialEnv
  }
  if pfxOut.exitCode != 0 then
    throw <| IO.userError s!"official Lean candidate '{bin}' failed `--print-prefix` (exit {pfxOut.exitCode})"
  let rawPfx := pfxOut.stdout.trimAscii.toString
  if rawPfx.isEmpty then
    throw <| IO.userError s!"official Lean candidate '{bin}' returned an empty `--print-prefix`"
  let pfx ← IO.FS.realPath (FilePath.mk rawPfx)
  -- Reject PaperLean toolchains (must be official Lean, not PaperLean).
  if (← (pfx / "bin" / "paperlean").pathExists) ||
     (← (pfx / "lib" / "lean" / "Lean" / "PaperLean.olean").pathExists) ||
     (← (pfx / "share" / "paperlean").pathExists) then
    throw <| IO.userError s!"official Lean candidate '{bin}' is a PaperLean toolchain, not official {officialToolchainSpec}"
  let probeEnv := officialProbeEnv realBin pfx
  let ghOut ← IO.Process.output { cmd := realBin.toString, args := #["--githash"], env := probeEnv }
  if ghOut.exitCode != 0 then
    throw <| IO.userError s!"official Lean candidate '{bin}' failed `--githash` (exit {ghOut.exitCode})"
  let gh := ghOut.stdout.trimAscii.toString
  if gh != Lean.githash then
    throw <| IO.userError s!"official Lean candidate '{bin}' has githash '{gh}', expected official {officialToolchainSpec} githash '{Lean.githash}'"
  let verOut ← IO.Process.output { cmd := realBin.toString, args := #["--version"], env := probeEnv }
  if verOut.exitCode != 0 then
    throw <| IO.userError s!"official Lean candidate '{bin}' failed `--version` (exit {verOut.exitCode})"
  let ver := (verOut.stdout.splitOn "\n").headD "" |>.trimAscii.toString
  if !ver.contains s!"version {upstreamLeanVersion}" || !ver.contains Lean.githash then
    throw <| IO.userError s!"official Lean candidate '{bin}' reported unexpected version '{ver}' (expected {officialToolchainSpec})"
  -- Negative probe: official Lean must reject `import Lean.PaperLean` (also rejects fake `exit 0` stubs).
  let (plRc, _, _) ← runWithStdin realBin.toString #["--stdin"] "import Lean.PaperLean\n" probeEnv
  if plRc == 0 then
    throw <| IO.userError s!"official Lean candidate '{bin}' unexpectedly accepted `import Lean.PaperLean`; refusing to treat it as official {officialToolchainSpec}"
  -- Positive probe: official Lean must actually elaborate `#eval Lean.versionString`.
  let (okRc, okOut, okErr) ← runWithStdin realBin.toString #["--stdin"] "import Lean\n#eval Lean.versionString\n" probeEnv
  let expectedVerLit := s!"\"{upstreamLeanVersion}\""
  if okRc != 0 || !okOut.contains expectedVerLit then
    throw <| IO.userError s!"official Lean candidate '{bin}' failed compiler verification probe (exit {okRc}, stdout='{okOut.trimAscii.toString}', stderr='{okErr.trimAscii.toString}')"
  -- Compute verified compiler identity from binary + all core shared runtime libs + sysroot + version + githash.
  let binHash := Lean.PaperLean.OLeanPack.hashBytes (← IO.FS.readBinFile realBin)
  let mut libHashes : Array String := #[]
  for lib in leanSharedDynlibs pfx do
    if ← lib.path.pathExists then
      let h := Lean.PaperLean.OLeanPack.hashBytes (← IO.FS.readBinFile lib.path)
      libHashes := libHashes.push s!"{lib.name}={h}"
  let libFp := if libHashes.isEmpty then "static" else ",".intercalate libHashes.toList
  let fp := s!"v3\n{officialToolchainSpec}\n{upstreamLeanVersion}\n{gh}\n{ver}\n{pfx}\n{binHash}\n{libFp}"
  let compilerId := Lean.PaperLean.OLeanPack.hashBytes fp.toUTF8
  return {
    path := realBin
    sysroot := pfx
    sharedLibPath := officialSharedLibs pfx
    version := ver
    githash := gh
    compilerId
  }

/-- Reads `depHash.hex` from `mod.traceFile`, if present and valid. -/
public def readModuleTraceHash (mod : Module) : IO (Option String) := do
  match ← (IO.FS.readFile mod.traceFile).toBaseIO with
  | .error _ => return none
  | .ok contents =>
    match Json.parse contents >>= BuildMetadata.fromJson? with
    | .ok md => return some md.depHash.hex
    | .error _ => return none

/-- Computes a content digest of `mod.oleanFile` (empty if unreadable). -/
def hashOleanFile (mod : Module) : IO String := do
  match ← (IO.FS.readBinFile mod.oleanFile).toBaseIO with
  | .ok bytes => return Lean.PaperLean.OLeanPack.hashBytes bytes
  | .error _ => return ""

/-- Reads the recorded heartbeat JSON for `(mod, traceHash)` if it exists and matches. -/
public def readRecord (wsDir : FilePath) (modName : Name) (traceHash : String) :
    IO (Option ModuleHeartbeatRecord) := do
  let file := recordFile wsDir modName traceHash
  match ← (IO.FS.readFile file).toBaseIO with
  | .error _ => return none
  | .ok text =>
    match Json.parse text >>= fromJson? (α := ModuleHeartbeatRecord) with
    | .ok rec =>
      if rec.module == modName.toString && rec.traceHash == traceHash then
        return some rec
      return none
    | .error _ => return none

/-- Optional localization data for Stock adaptation. Only read the raw record for this
build. Neither an empirical threshold nor an older verdict can skip Stock verification. -/
public def advisoryRecord (wsDir : FilePath) (mod : Module) :
    IO (Option ModuleHeartbeatRecord) := do
  let some traceHash ← readModuleTraceHash mod | return none
  let some record ← readRecord wsDir mod.name traceHash | return none
  return if record.format == 1 then some record else none

@[extern "lean_paperlean_hash_file"]
opaque hashFileNative (path : @& String) (snapGen : UInt64) : IO (Option String)

@[extern "lean_paperlean_prefetch_file_hashes"]
opaque prefetchFileHashesNative (paths : @& Array String) (snapGen : UInt64) : IO Unit

@[extern "lean_paperlean_effective_env_hash"]
opaque effectiveEnvHashNative (envOverrides : @& Array (String × Option String)) : IO String

@[extern "lean_paperlean_validate_observed_inputs"]
opaque validateObservedInputsNative
    (entries : @& Array (String × String × String × String × String))
    (wsDir : @& String) (snapGen : UInt64) : IO Bool

@[extern "lean_paperlean_run_traced_official"]
opaque runTracedOfficialNative
    (cmd : @& String) (args : @& Array String) (cwd : @& String)
    (envOverrides : @& Array (String × Option String))
    (tmpDir stdoutFile stderrFile : @& String) (snapGen : UInt64) :
    IO (Option (UInt32 × Bool × Array (String × String × String × String × String)))

/-- Per-`checkWorkspace` memoization for repeated `.olean` import inspection and file hashing so
shared transitive sysroot imports (such as `Init`) are parsed and hashed at most once per run. -/
structure OfficialCheckCache where
  fileHashes : IO.Ref (Std.HashMap String (Option String))
  oleanImports : IO.Ref (Std.HashMap String (Option (Array Name)))
  snapGen : UInt64

def mkOfficialCheckCache : IO OfficialCheckCache := do
  let gen ← Lean.PaperLean.nextFileGeneration
  return {
    fileHashes := ← IO.mkRef {}
    oleanImports := ← IO.mkRef {}
    snapGen := gen.toUInt64
  }

/-- Computes a streaming 256-bit content digest of a file's bytes, or `none` if unreadable. -/
def hashFileBytes? (p : FilePath) (cache? : Option OfficialCheckCache := none) : IO (Option String) := do
  let key := p.toString
  if let some cache := cache? then
    if let some cached := (← cache.fileHashes.get)[key]? then
      return cached
  let snapGen : UInt64 := match cache? with | some c => c.snapGen | none => 0
  let h ← hashFileNative key snapGen
  if let some cache := cache? then
    cache.fileHashes.modify (·.insert key h)
  return h

def validateObservedInputs (inputs : Array ObservedInput) (wsDir : FilePath)
    (snapGen : UInt64) : IO Bool := do
  let raw := inputs.map fun i => (i.path, i.kind, i.hash, i.linkTarget, i.metadata)
  validateObservedInputsNative raw wsDir.toString snapGen

/-- Computes a content digest of the effective official Lean invocation (`verdictFormatVersion`,
`effectiveEnvHash` without persisting raw env values, `weakLeanArgs`, `leanArgs`, `ModuleSetup`
JSON, source file path and current bytes, and current bytes of all workspace, `LEAN_PATH`, and
official sysroot transitive import artifacts, plugins, and dynlibs) so edits to source files,
environment, untraced options, or dependencies always invalidate cached official verdicts. Returns
`""` when `inputsComplete` is false, `envHash` is empty, or any input cannot be read (declining
cache reuse/publication). -/
def officialInvocationId (mod : Module) (setup : ModuleSetup)
    (sysrootArts : NameMap ImportArtifacts) (envHash : String) (inputsComplete : Bool)
    (cache? : Option OfficialCheckCache := none) : IO String := do
  unless inputsComplete && !envHash.isEmpty do return ""
  if let some cache := cache? then
    let mut prefetch : Array String := #[mod.leanFile.toString]
    for (_, arts) in setup.importArts.toArray do
      for part in arts.toArrays do
        for p in part do
          prefetch := prefetch.push p.toString
    for (_, arts) in sysrootArts.toArray do
      for part in arts.toArrays do
        for p in part do
          prefetch := prefetch.push p.toString
    for p in setup.plugins do prefetch := prefetch.push p.path.toString
    for p in setup.dynlibs do prefetch := prefetch.push p.toString
    prefetchFileHashesNative prefetch cache.snapGen
  let some srcHash ← hashFileBytes? mod.leanFile cache? | return ""
  let hashArtMap (m : NameMap ImportArtifacts) : IO (Option (Array (String × Array (String × String)))) := do
    let mut out : Array (String × Array (String × String)) := #[]
    for (nm, arts) in m.toArray.qsort (fun a b => a.1.toString < b.1.toString) do
      let mut paths : Array FilePath := #[]
      for part in arts.toArrays do
        paths := paths ++ part
      let mut phs : Array (String × String) := #[]
      for p in paths do
        let some h ← hashFileBytes? p cache? | return none
        phs := phs.push (p.toString, h)
      out := out.push (nm.toString, phs)
    return some out
  let some artHashes ← hashArtMap setup.importArts | return ""
  let some sysrootHashes ← hashArtMap sysrootArts | return ""
  let mut pluginHashes : Array (String × String) := #[]
  for p in setup.plugins do
    let some h ← hashFileBytes? p.path cache? | return ""
    pluginHashes := pluginHashes.push (p.path.toString, h)
  let mut dynlibHashes : Array (String × String) := #[]
  for p in setup.dynlibs do
    let some h ← hashFileBytes? p cache? | return ""
    dynlibHashes := dynlibHashes.push (p.toString, h)
  let payload : Json := Json.mkObj [
    ("format", toJson verdictFormatVersion),
    ("effectiveEnvHash", toJson envHash),
    ("weakLeanArgs", toJson mod.weakLeanArgs),
    ("leanArgs", toJson mod.leanArgs),
    ("setup", toJson setup),
    ("leanFile", toJson mod.leanFile.toString),
    ("srcHash", toJson srcHash),
    ("importArtHashes", toJson artHashes),
    ("sysrootArtHashes", toJson sysrootHashes),
    ("pluginHashes", toJson pluginHashes),
    ("dynlibHashes", toJson dynlibHashes)
  ]
  return Lean.PaperLean.OLeanPack.hashBytes payload.compress.toUTF8

/-- Reads a cached official verdict for `(mod, traceHash, oleanHash, invocationId)` bound to the
verified `compiler`, current `verdictFormatVersion`, and live validation of all kernel-observed
external inputs captured when the verdict was produced. Pre-v8 verdicts are automatically
invalidated. -/
def readCachedVerdict (wsDir : FilePath) (modName : Name) (traceHash oleanHash invocationId : String)
    (compiler : OfficialCompiler) (snapGen : UInt64 := 0) : IO (Option OfficialVerdict) := do
  if traceHash.isEmpty || oleanHash.isEmpty || invocationId.isEmpty then return none
  let file := verdictFile wsDir modName traceHash
  match ← (IO.FS.readFile file).toBaseIO with
  | .error _ => return none
  | .ok text =>
    match Json.parse text >>= fromJson? (α := OfficialVerdict) with
    | .ok v =>
      if v.format == verdictFormatVersion &&
         v.observedInputsTracked &&
         v.module == modName.toString &&
         v.traceHash == traceHash &&
         v.oleanHash == oleanHash &&
         v.invocationId == invocationId &&
         v.officialToolchain == officialToolchainSpec &&
         v.officialGithash == compiler.githash &&
         v.officialCompilerId == compiler.compilerId then
        if ← validateObservedInputs v.observedInputs wsDir snapGen then
          return some v
      return none
    | .error _ => return none

/-- Reason why a declaration is flagged for official re-check, or `none` if it is within the
empirically safe region. In exact mode (`isExact` or `thresholdPermille == 0`), every recorded
declaration (including unlimited `max == 0` intervals) is flagged. -/
public def flagReason? (d : DeclHeartbeat) (thresholdPermille : Nat) (isExact : Bool := false) :
    Option String :=
  if isExact || thresholdPermille == 0 then
    some "exact"
  else if d.max == 0 then
    none
  else if d.used * 1000 ≥ d.max * thresholdPermille then
    some "threshold"
  else if d.max < defaultMaxHeartbeatsRaw then
    some "lowered_max_heartbeats"
  else
    none

def posLe (l1 c1 l2 c2 : Nat) : Bool :=
  l1 < l2 || (l1 == l2 && c1 ≤ c2)

def isNamedDecl (name : String) : Bool :=
  !name.isEmpty && !name.startsWith "<"

def declIdentityKey (d : DeclHeartbeat) : String × Nat × Nat :=
  if isNamedDecl d.name then (d.name, 0, 0) else (d.name, d.line, d.col)

def mergeDeclHeartbeat (prev d : DeclHeartbeat) : DeclHeartbeat :=
  let maxUsed := if d.used ≥ prev.used then d.used else prev.used
  let effMax :=
    if prev.max == 0 then d.max
    else if d.max == 0 then prev.max
    else min prev.max d.max
  let (line, col) :=
    if prev.line == 0 then (d.line, d.col)
    else if d.line == 0 then (prev.line, prev.col)
    else if posLe prev.line prev.col d.line d.col then (prev.line, prev.col)
    else (d.line, d.col)
  let (endLine, endCol) :=
    if prev.endLine == 0 then (d.endLine, d.endCol)
    else if d.endLine == 0 then (prev.endLine, prev.endCol)
    else if posLe prev.endLine prev.endCol d.endLine d.endCol then (d.endLine, d.endCol)
    else (prev.endLine, prev.endCol)
  { prev with
    line, col, endLine, endCol
    used := maxUsed
    max := effMax
    start := min prev.start d.start
    «end» := max prev.«end» d.«end»
  }

/-- Deduplicates multiple `runCore`/async intervals for the same declaration (by declaration name
for named declarations, or `(name, line, col)` for unnamed intervals), keeping the enclosing source
range, max `used`, and min non-zero `max`. -/
def deduplicateDecls (decls : Array DeclHeartbeat) : Array DeclHeartbeat := Id.run do
  let mut byKey : Std.HashMap (String × Nat × Nat) DeclHeartbeat := {}
  let mut order : Array (String × Nat × Nat) := #[]
  for d in decls do
    let key := declIdentityKey d
    match byKey[key]? with
    | none =>
      byKey := byKey.insert key d
      order := order.push key
    | some prev =>
      byKey := byKey.insert key (mergeDeclHeartbeat prev d)
  let mut out : Array DeclHeartbeat := #[]
  for key in order do
    if let some d := byKey[key]? then
      out := out.push d
  return out

/-- Deduplicates multiple `runCore`/async intervals and returns flagged `(decl, reason)` pairs. -/
public def flaggedDecls (rec : ModuleHeartbeatRecord) (thresholdPermille : Nat)
    (isExact : Bool := false) : Array (DeclHeartbeat × String) := Id.run do
  let mut out : Array (DeclHeartbeat × String) := #[]
  for d in deduplicateDecls rec.decls do
    if let some reason := flagReason? d thresholdPermille isExact then
      out := out.push (d, reason)
  return out

def spanContainsPos (d : DeclHeartbeat) (nextLineAfter : Nat → Nat)
    (posLine posCol : Nat) : Bool :=
  if d.line == 0 || posLine == 0 then
    false
  else if d.endLine ≥ d.line && d.endLine > 0 then
    posLe d.line d.col posLine posCol && posLe posLine posCol d.endLine d.endCol
  else
    posLine ≥ d.line && posLine ≤ nextLineAfter d.line

def spanContainedIn (inner outer : DeclHeartbeat) : Bool :=
  inner.line > 0 && outer.line > 0 &&
  inner.endLine ≥ inner.line && outer.endLine ≥ outer.line &&
  posLe outer.line outer.col inner.line inner.col &&
  posLe inner.endLine inner.endCol outer.endLine outer.endCol

def spanStrictlyContainedIn (inner outer : DeclHeartbeat) : Bool :=
  spanContainedIn inner outer &&
  !(inner.line == outer.line && inner.col == outer.col &&
    inner.endLine == outer.endLine && inner.endCol == outer.endCol)

/-- Attributes official diagnostics to each flagged declaration using recorded 2D source ranges
`(line, col)..(endLine, endCol)` (with line-span fallback for legacy records), giving each flagged
declaration its own `officialStatus`:
- `"official_passed"`: official Lean succeeded, or failed strictly in other declaration(s) with
  unambiguous, non-overlapping spans after parsing the header cleanly.
- `"official_failed"`: an official error/timeout diagnostic fell unambiguously within this
  declaration's span (unique owning declaration).
- `"not_verified"`: official Lean failed before reaching declarations (e.g. an early import/header
  error), failed without a source position (`posLine == 0` / empty diagnostics), or an error fell
  within multiple overlapping declaration spans (ambiguous attribution, such as macro-expanded
  declarations sharing a span or legacy same-line records without columns). -/
def attributeDeclReports (rec : ModuleHeartbeatRecord)
    (flagged : Array (DeclHeartbeat × String)) (verdict : OfficialVerdict) :
    Array FlaggedDeclReport := Id.run do
  let dedupAll := deduplicateDecls rec.decls
  let namedAll := dedupAll.filter (fun d => isNamedDecl d.name)
  -- Distinct top-level owners:
  -- - all named declarations, plus
  -- - unnamed intervals that are neither nested inside a named declaration nor mere command
  --   wrappers (e.g. `set_option ... in`) strictly enclosing a more specific inner interval.
  let allOwners := dedupAll.filter fun d =>
    isNamedDecl d.name ||
    (!namedAll.any (spanContainedIn d ·) && !dedupAll.any (spanStrictlyContainedIn · d))
  -- Collect sorted distinct start lines of all recorded declarations in this module.
  let mut lines : Array Nat := #[]
  for d in allOwners do
    if d.line > 0 && !lines.contains d.line then
      lines := lines.push d.line
  let sortedLines := lines.qsort (· < ·)
  let firstDeclLine := sortedLines[0]?.getD 0
  let nextLineAfter (ln : Nat) : Nat :=
    match sortedLines.find? (· > ln) with
    | some nxt => nxt - 1
    | none => 1000000000
  let isErr (diag : OfficialDiagnostic) : Bool :=
    diag.severity == "error" || diag.isHeartbeatTimeout
  let errDiags := verdict.diagnostics.filter isErr
  let hasUnpositionedFail :=
    !verdict.passed && (errDiags.isEmpty || errDiags.any (fun diag => diag.posLine == 0))
  let hasPreDeclError :=
    !verdict.passed &&
    errDiags.any (fun diag => diag.posLine > 0 && (firstDeclLine == 0 || diag.posLine < firstDeclLine))
  let diagMatchesDecl (d : DeclHeartbeat) (diag : OfficialDiagnostic) : Bool :=
    if d.line > 0 && diag.posLine > 0 then
      spanContainsPos d nextLineAfter diag.posLine diag.posCol
    else if isNamedDecl d.name then
      diag.data.contains d.name
    else
      false
  let mut out : Array FlaggedDeclReport := #[]
  for (d, reason) in flagged do
    let effEndLine :=
      if d.endLine ≥ d.line && d.endLine > 0 then d.endLine
      else if d.line > 0 then nextLineAfter d.line
      else 0
    let matched := verdict.diagnostics.filter (diagMatchesDecl d ·)
    let matchedErrs := matched.filter isErr
    let ownerCount (diag : OfficialDiagnostic) : Nat :=
      (allOwners.filter (diagMatchesDecl · diag)).size
    let unambiguousFail := matchedErrs.any fun diag => ownerCount diag ≤ 1
    let ambiguousMatch := matchedErrs.any fun diag => ownerCount diag > 1
    let officialStatus :=
      if verdict.passed then
        "official_passed"
      else if unambiguousFail then
        "official_failed"
      else if ambiguousMatch || hasUnpositionedFail || hasPreDeclError || d.line == 0 then
        "not_verified"
      else
        "official_passed"
    out := out.push {
      name := d.name
      line := d.line
      col := d.col
      endLine := effEndLine
      endCol := d.endCol
      used := d.used
      max := d.max
      reason
      officialStatus
      officialDiagnostics := matched
    }
  return out

/-- Parses `--json` lines produced by official `lean` into `OfficialDiagnostic`s. -/
def parseOfficialDiagnostics (stdout stderr : String) : Array OfficialDiagnostic := Id.run do
  let mut out : Array OfficialDiagnostic := #[]
  for line in stdout.splitOn "\n" do
    let line := line.trimAscii.toString
    if line.isEmpty then continue
    if let .ok j := Json.parse line then
      let sev := (j.getObjValAs? String "severity").toOption.getD "info"
      let data := (j.getObjValAs? String "data").toOption.getD ""
      let posObj := (j.getObjVal? "pos").toOption
      let posLine := posObj.bind (fun p => (p.getObjValAs? Nat "line").toOption) |>.getD 0
      let posCol := posObj.bind (fun p => (p.getObjValAs? Nat "column").toOption) |>.getD 0
      if sev == "error" || data.contains "maximum number of heartbeats" then
        out := out.push {
          severity := sev
          posLine
          posCol
          data
          isHeartbeatTimeout := data.contains "maximum number of heartbeats"
        }
  let errTrim := stderr.trimAscii.toString
  if !errTrim.isEmpty && out.isEmpty then
    out := out.push {
      severity := "error"
      posLine := 0
      data := errTrim
      isHeartbeatTimeout := errTrim.contains "maximum number of heartbeats"
    }
  return out

/-- Copies a `Name` onto the regular Lean heap so it does not retain pointers into a compacted
`.olean` region after `CompactedRegion.free`. -/
def detachName : Name → Name
  | .anonymous => .anonymous
  | .str p s => .str (detachName p) (String.ofList s.toList)
  | .num p n => .num (detachName p) (toString n).toNat!

/-- Reads the compiled `ModuleData.imports` from an `.olean` part chain into heap-detached `Name`s
and returns the mapped regions separately so `parts` (and every `ModuleData` pointing into those
regions) is released before any `CompactedRegion.free` call. -/
@[noinline]
unsafe def readOleanImportNamesAndRegions (oleanParts : Array FilePath) :
    IO (Option (Array Name × Array CompactedRegion)) := do
  match ← (Lean.readModuleDataParts oleanParts).toBaseIO with
  | .error _ => return none
  | .ok parts =>
    let mut out : Array Name := #[]
    let mut regs : Array CompactedRegion := #[]
    for (mdata, reg) in parts do
      for imp in mdata.imports do
        out := out.push (detachName imp.module)
      regs := regs.push reg
    return some (out, regs)

/-- Reads the compiled `ModuleData.imports` from an `.olean` part chain and frees its compacted
regions safely in reverse order after all `ModuleData` references have been dropped. -/
unsafe def readOleanImportNamesUnsafe (oleanParts : Array FilePath) : IO (Option (Array Name)) := do
  let some (out, regs) ← readOleanImportNamesAndRegions oleanParts | return none
  for reg in regs.reverse do
    reg.free
  return some out

@[implemented_by readOleanImportNamesUnsafe]
def readOleanImportNames (_oleanParts : Array FilePath) : IO (Option (Array Name)) :=
  pure none

/-- Builds `ImportArtifacts` and the `.olean` part paths for an on-disk workspace module `m`. -/
def moduleOnDiskImportArts (m : Module) : IO (Option (ImportArtifacts × Array FilePath)) := do
  unless ← m.oleanFile.pathExists do return none
  let mut oleans : Array FilePath := #[m.oleanFile]
  if ← m.oleanServerFile.pathExists then
    oleans := oleans.push m.oleanServerFile
    if ← m.oleanPrivateFile.pathExists then
      oleans := oleans.push m.oleanPrivateFile
  let mut irs : Array FilePath := #[]
  if ← m.irSigFile.pathExists then
    irs := irs.push m.irSigFile
    if ← m.irFile.pathExists then
      irs := irs.push m.irFile
  let arts := if irs.isEmpty then .ofArrays #[oleans] else .ofArrays #[oleans, irs]
  return some (arts, oleans)

/-- Builds `ImportArtifacts` and `.olean` part paths for a non-workspace `.olean` found on `LEAN_PATH`. -/
def oleanPathImportArts (olean : FilePath) : IO (Option (ImportArtifacts × Array FilePath)) := do
  unless ← olean.pathExists do return none
  let mut oleans : Array FilePath := #[olean]
  let srv := olean.addExtension "server"
  if ← srv.pathExists then
    oleans := oleans.push srv
    let priv := olean.addExtension "private"
    if ← priv.pathExists then
      oleans := oleans.push priv
  let mut irs : Array FilePath := #[]
  let irSig := olean.withExtension "ir.sig"
  if ← irSig.pathExists then
    irs := irs.push irSig
    let ir := olean.withExtension "ir"
    if ← ir.pathExists then
      irs := irs.push ir
  let arts := if irs.isEmpty then .ofArrays #[oleans] else .ofArrays #[oleans, irs]
  return some (arts, oleans)

/-- Searches `sp` in order for `mod`'s `.olean` file. -/
def findOleanOnSearchPath (sp : System.SearchPath) (nm : Name) : IO (Option FilePath) := do
  for dir in sp do
    let p := Lean.modToFilePath dir nm "olean"
    if ← p.pathExists then
      return some p
  return none

def readOleanImportNamesCached (oleanParts : Array FilePath)
    (cache? : Option OfficialCheckCache := none) : IO (Option (Array Name)) := do
  let key := "\x00".intercalate (oleanParts.toList.map (·.toString))
  if let some cache := cache? then
    if let some cached := (← cache.oleanImports.get)[key]? then
      return cached
  let res ← readOleanImportNames oleanParts
  if let some cache := cache? then
    cache.oleanImports.modify (·.insert key res)
  return res

/-- Parses `mod.leanFile`'s header using Lean's actual header parser (`Lean.parseImports'`) and
resolves the full transitive import closure across workspace modules, `ws.leanPath`, and
`compiler.sysroot/lib/lean` (using compiled `.olean` import metadata for transitive edges, including
imports inside the official sysroot).
Returns `(isModule, wsImportArts, sysrootImportArts, inputsComplete)` where `inputsComplete` is
`false` if the header cannot be parsed or any direct or transitive import cannot be resolved cleanly. -/
def collectOfficialImportArts (ws : Workspace) (compiler : OfficialCompiler) (mod : Module)
    (cache? : Option OfficialCheckCache := none) :
    IO (Bool × NameMap ImportArtifacts × NameMap ImportArtifacts × Bool) := do
  let .ok text ← (IO.FS.readFile mod.leanFile).toBaseIO | return (false, {}, {}, false)
  let .ok header ← (Lean.parseImports' text mod.leanFile.toString).toBaseIO
    | return (false, {}, {}, false)
  let officialLibDir := compiler.sysroot / "lib" / "lean"
  let mut arts : NameMap ImportArtifacts := {}
  let mut sysrootArts : NameMap ImportArtifacts := {}
  let mut seen : Std.HashSet Name := {}
  let mut complete := true
  let mut frontier : Array Name := #[]
  for imp in header.imports do
    unless seen.contains imp.module do
      seen := seen.insert imp.module
      frontier := frontier.push imp.module
  while !frontier.isEmpty do
    -- Resolve each frontier module's artifact paths and read its `.olean` imports in parallel
    -- batches (up to 16 concurrent tasks) to avoid serial NFS latency on large stdlib closures.
    let mut results : Array (Name × Option (Bool × ImportArtifacts × Array Name)) := #[]
    let batchSize : Nat := 16
    let mut idx := 0
    while idx < frontier.size do
      let stop := min (idx + batchSize) frontier.size
      let mut tasks : Array (Name × Task (Except IO.Error (Option (Bool × ImportArtifacts × Array Name)))) := #[]
      for j in [idx:stop] do
        let nm := frontier[j]!
        let task ← IO.asTask (prio := .dedicated) do
          if let some depMod := ws.findModule? nm then
            match ← moduleOnDiskImportArts depMod with
            | some (a, oleans) =>
              match ← readOleanImportNamesCached oleans cache? with
              | some subImps => return some (false, a, subImps)
              | none => return none
            | none => return none
          else if let some olean ← findOleanOnSearchPath ws.leanPath nm then
            match ← oleanPathImportArts olean with
            | some (a, oleans) =>
              match ← readOleanImportNamesCached oleans cache? with
              | some subImps => return some (false, a, subImps)
              | none => return none
            | none => return none
          else if let some stdOlean ← findOleanOnSearchPath [officialLibDir] nm then
            match ← oleanPathImportArts stdOlean with
            | some (a, oleans) =>
              match ← readOleanImportNamesCached oleans cache? with
              | some subImps => return some (true, a, subImps)
              | none => return none
            | none => return none
          else
            return none
        tasks := tasks.push (nm, task)
      for (nm, task) in tasks do
        match task.get with
        | .ok res => results := results.push (nm, res)
        | .error _ => results := results.push (nm, none)
      idx := stop
    let mut nextFrontier : Array Name := #[]
    for (nm, res?) in results do
      match res? with
      | some (isSysroot, a, subImps) =>
        if isSysroot then
          sysrootArts := sysrootArts.insert nm a
        else
          arts := arts.insert nm a
        for sub in subImps do
          unless seen.contains sub do
            seen := seen.insert sub
            nextFrontier := nextFrontier.push sub
      | none =>
        complete := false
    frontier := nextFrontier
  return (header.isModule, arts, sysrootArts, complete)

/-- Constructs a standard upstream `Lean.ModuleSetup` for official Lean from the current workspace
configuration (`mod.leanOptions`), Lean's actual parsed header (`isModule` and transitive
`importArts`), and `plugins`/`dynlibs` from the freshest available setup side-file
(`setup.paperlean` preferred over `setup.json`), without reusing stale options, stale `imports?`,
or stale `importArts` from an earlier build (H1/L1). Returns `(setup, sysrootArts, inputsComplete)`. -/
def buildOfficialSetup (ws : Workspace) (compiler : OfficialCompiler) (mod : Module)
    (cache? : Option OfficialCheckCache := none) :
    IO (ModuleSetup × NameMap ImportArtifacts × Bool) := do
  let (isModHeader, wsArts, sysrootArts, inputsComplete) ← collectOfficialImportArts ws compiler mod cache?
  let mut dynlibs : Array FilePath := #[]
  let mut plugins : Array Plugin := #[]
  let paperleanSetup := mod.irPath "setup.paperlean"
  let setupCandidate? ← do
    if ← paperleanSetup.pathExists then pure (some paperleanSetup)
    else if ← mod.setupFile.pathExists then pure (some mod.setupFile)
    else pure none
  if let some sf := setupCandidate? then
    if let .ok setup ← (ModuleSetup.load sf).toBaseIO then
      dynlibs := setup.dynlibs
      plugins := setup.plugins
    else if let .ok setupText ← (IO.FS.readFile sf).toBaseIO then
      if let .ok j := Json.parse setupText then
        if let .ok d := j.getObjValAs? (Array FilePath) "dynlibs" then dynlibs := d
        if let .ok p := j.getObjValAs? (Array Plugin) "plugins" then plugins := p
  return ({
    name := mod.name
    package? := some mod.pkg.baseName.toString
    isModule := isModHeader
    imports? := none
    importArts := wsArts
    dynlibs
    plugins
    options := mod.leanOptions
  }, sysrootArts, inputsComplete)

/-- Recompiles a single module with verified official Lean in an environment constructed strictly
from the verified official prefix (isolated from PaperLean's runtime shared libraries and stdlib),
preserving the module's Lake setup and `importArts` without modifying workspace artifacts, while
observing external filesystem inputs so verdicts are cached only when the complete input set is
established and stable. -/
def runOfficialCheck (ws : Workspace) (compiler : OfficialCompiler)
    (mod : Module) (setup : ModuleSetup) (sysrootArts : NameMap ImportArtifacts)
    (env : Array (String × Option String)) (envHash : String)
    (traceHash oleanHash invocationId : String) (preSnapGen : UInt64)
    (cacheVerdict : Bool := true) : IO OfficialVerdict := do
  let tmpDir := heartbeatsDir ws.dir / s!"tmp-official-{← IO.Process.getPID}-{← freshGeneration}"
  IO.FS.createDirAll tmpDir
  try
    let setupFile := tmpDir / "setup.json"
    IO.FS.writeFile setupFile ((toJson setup).compress ++ "\n")
    let outOlean := tmpDir / "out.olean"
    let stdoutFile := tmpDir / "stdout.txt"
    let stderrFile := tmpDir / "stderr.txt"
    let args := mod.weakLeanArgs ++ mod.leanArgs ++ #[
      "--json", "--setup", setupFile.toString,
      "-o", outOlean.toString,
      mod.leanFile.toString
    ]
    let (exitCode, stdoutStr, stderrStr, tracked, observedInputs) ←
      match ← runTracedOfficialNative compiler.path.toString args ws.dir.toString env
              tmpDir.toString stdoutFile.toString stderrFile.toString preSnapGen with
      | some (rc, trk, rawInputs) =>
        let outS := (← (IO.FS.readFile stdoutFile).toBaseIO).toOption.getD ""
        let errS := (← (IO.FS.readFile stderrFile).toBaseIO).toOption.getD ""
        let inputs := rawInputs.map fun (path, kind, hash, linkTarget, metadata) =>
          { path, kind, hash, linkTarget, metadata : ObservedInput }
        pure (rc, outS, errS, trk, inputs)
      | none =>
        let out ← IO.Process.output {
          cmd := compiler.path.toString
          args
          cwd := ws.dir
          env
        }
        pure (out.exitCode, out.stdout, out.stderr, false, #[])
    let diags := parseOfficialDiagnostics stdoutStr stderrStr
    let verdict : OfficialVerdict := {
      format := verdictFormatVersion
      module := mod.name.toString
      traceHash
      oleanHash
      invocationId
      officialToolchain := officialToolchainSpec
      officialVersion := compiler.version
      officialGithash := compiler.githash
      officialCompilerId := compiler.compilerId
      exitCode := exitCode.toNat
      passed := exitCode == 0
      diagnostics := diags
      observedInputsTracked := tracked
      observedInputs
    }
    if cacheVerdict && tracked && !traceHash.isEmpty && !oleanHash.isEmpty && !invocationId.isEmpty then
      let postCache ← mkOfficialCheckCache
      let stableInvId ← officialInvocationId mod setup sysrootArts envHash true (some postCache)
      if stableInvId == invocationId then
        if ← validateObservedInputs observedInputs ws.dir postCache.snapGen then
          IO.FS.createDirAll (heartbeatsDir ws.dir)
          publishFile (verdictFile ws.dir mod.name traceHash) (·.putStr ((toJson verdict).compress ++ "\n"))
    return verdict
  finally
    removePath tmpDir

/-- All built workspace modules (dependencies first, then root) that have no matching PaperLean
heartbeat record. Lake traces (including `synthetic: true` artifact-cache restores) do not prove
which compiler built an artifact, so unrecorded modules are conservatively treated as unknown. -/
public def unknownModules (ws : Workspace) : IO (Array Module) := do
  let depMods ← (dependencies ws).flatMapM builtModules
  let rootMods ← builtModules ws.root
  let mut out : Array Module := #[]
  for mod in depMods ++ rootMods do
    if ← mod.oleanFile.pathExists then
      match ← readModuleTraceHash mod with
      | some h =>
        if (← readRecord ws.dir mod.name h).isNone then
          out := out.push mod
      | none =>
        out := out.push mod
  return out

/-- Checks all built dependency and root modules according to `mode`:
- Empirical screening (`report`, `recheck`, `rebuild` with `thresholdPermille > 0`): unflagged
  recorded modules are reported `"below_threshold"` (`verification: "estimated"`), flagged modules
  are checked by verified official Lean (`verification: "official"`), and unrecorded modules are
  reported `"unknown"` (or officially checked under `recheck`).
- Exact mode (`exact`, or `PAPERLEAN_HEARTBEAT_THRESHOLD_PERMILLE=0`): every built module is
  checked by verified official Lean independently of whether its record has flags (including empty
  records, unlimited `maxHeartbeats 0` intervals, and unrecorded modules).
Writes a machine-readable JSON report and returns 0 if no official check failed (1 otherwise). -/
public def checkWorkspace (ws : Workspace) (mode : CheckMode)
    (reportPath? : Option FilePath := none) : IO UInt32 := do
  let thresholdPermille ← match (← IO.getEnv "PAPERLEAN_HEARTBEAT_THRESHOLD_PERMILLE").bind String.toNat? with
    | some n => pure n
    | none => pure defaultThresholdPermille
  let isExact := (mode == .exact) || thresholdPermille == 0
  let depMods ← (dependencies ws).flatMapM builtModules
  let rootMods ← builtModules ws.root
  let checkCache ← mkOfficialCheckCache
  let officialRef ← IO.mkRef (none : Option (OfficialCompiler × Array (String × Option String) × String))
  let getOfficial : IO (OfficialCompiler × Array (String × Option String) × String) := do
    if let some c ← officialRef.get then return c
    let bin ← findOfficialLean
    let c ← verifyOfficialLean bin
    let env ← officialChildEnv ws c
    let envHash ← effectiveEnvHashNative env
    officialRef.set (some (c, env, envHash))
    return (c, env, envHash)
  let mut summary : ReportSummary := {}
  let mut reports : Array ModuleReport := #[]
  let mut anyFailed := false
  let allMods : Array (Module × Bool) :=
    (depMods.map (·, true)) ++ (rootMods.map (·, false))
  for (mod, isDep) in allMods do
    unless ← mod.oleanFile.pathExists do continue
    let traceHash? ← readModuleTraceHash mod
    let rec? ← match traceHash? with
      | some h => readRecord ws.dir mod.name h
      | none => pure none
    match traceHash?, rec? with
    | some h, some rec =>
      summary := { summary with checked := summary.checked + 1 }
      let flagged := flaggedDecls rec thresholdPermille isExact
      let needsOfficial := isExact || !flagged.isEmpty
      if !needsOfficial then
        summary := { summary with belowThreshold := summary.belowThreshold + 1 }
        reports := reports.push {
          module := mod.name.toString
          isDependency := isDep
          traceHash := h
          status := "below_threshold"
          verification := "estimated"
          recordedDecls := some rec.decls.size
        }
      else
        if !flagged.isEmpty then
          summary := { summary with flagged := summary.flagged + 1 }
        summary := { summary with officialChecked := summary.officialChecked + 1 }
        let (compiler, childEnv, envHash) ← getOfficial
        let oleanHash ← hashOleanFile mod
        let (setup, sysrootArts, inputsComplete) ← buildOfficialSetup ws compiler mod (some checkCache)
        let invId ← officialInvocationId mod setup sysrootArts envHash inputsComplete (some checkCache)
        let (verdict, cached) ← match ← readCachedVerdict ws.dir mod.name h oleanHash invId compiler checkCache.snapGen with
          | some v => pure (v, true)
          | none => pure (← runOfficialCheck ws compiler mod setup sysrootArts childEnv envHash h oleanHash invId checkCache.snapGen, false)
        if cached then summary := { summary with cached := summary.cached + 1 }
        let declReports := attributeDeclReports rec flagged verdict
        if verdict.passed then
          summary := { summary with officialPassed := summary.officialPassed + 1 }
        else
          summary := { summary with officialFailed := summary.officialFailed + 1 }
          anyFailed := true
        reports := reports.push {
          module := mod.name.toString
          isDependency := isDep
          traceHash := h
          status := if verdict.passed then "official_passed" else "official_failed"
          verification := "official"
          recordedDecls := some rec.decls.size
          cached
          flaggedDecls := declReports
          officialExitCode := some verdict.exitCode
          officialCompilerId := some verdict.officialCompilerId
          officialDiagnostics := verdict.diagnostics
        }
    | traceHash?, _ =>
      let h := traceHash?.getD ""
      if isExact || mode == .recheck then
        summary := { summary with
          checked := summary.checked + 1
          officialChecked := summary.officialChecked + 1
        }
        let (compiler, childEnv, envHash) ← getOfficial
        let oleanHash ← hashOleanFile mod
        let (setup, sysrootArts, inputsComplete) ← buildOfficialSetup ws compiler mod (some checkCache)
        let invId ← officialInvocationId mod setup sysrootArts envHash inputsComplete (some checkCache)
        let (verdict, cached) ←
          if !h.isEmpty then
            match ← readCachedVerdict ws.dir mod.name h oleanHash invId compiler checkCache.snapGen with
            | some v => pure (v, true)
            | none => pure (← runOfficialCheck ws compiler mod setup sysrootArts childEnv envHash h oleanHash invId checkCache.snapGen (cacheVerdict := true), false)
          else
            pure (← runOfficialCheck ws compiler mod setup sysrootArts childEnv envHash "" oleanHash invId checkCache.snapGen (cacheVerdict := false), false)
        if cached then summary := { summary with cached := summary.cached + 1 }
        if verdict.passed then
          summary := { summary with officialPassed := summary.officialPassed + 1 }
        else
          summary := { summary with officialFailed := summary.officialFailed + 1 }
          anyFailed := true
        reports := reports.push {
          module := mod.name.toString
          isDependency := isDep
          traceHash := h
          status := if verdict.passed then "official_passed" else "official_failed"
          verification := "official"
          cached
          officialExitCode := some verdict.exitCode
          officialCompilerId := some verdict.officialCompilerId
          officialDiagnostics := verdict.diagnostics
        }
      else
        summary := { summary with unknown := summary.unknown + 1 }
        reports := reports.push {
          module := mod.name.toString
          isDependency := isDep
          traceHash := h
          status := "unknown"
          verification := "none"
        }
  let verifiedId := (← officialRef.get).map (·.1.compilerId)
  let report : HeartbeatReport := {
    format := reportFormatVersion
    mode := if isExact then "exact" else "empirical"
    thresholdPermille := if isExact then 0 else thresholdPermille
    officialToolchain := officialToolchainSpec
    officialCompilerId := verifiedId
    summary
    modules := reports
  }
  let reportText := (toJson report).pretty ++ "\n"
  let defaultFile := defaultReportFile ws.dir
  IO.FS.createDirAll (heartbeatsDir ws.dir)
  publishFile defaultFile (·.putStr reportText)
  if let some custom := reportPath? then
    if let some parent := custom.parent then IO.FS.createDirAll parent
    publishFile custom (·.putStr reportText)
  IO.println s!"paperlean official-heartbeats ({report.mode}): checked={summary.checked} \
    below_threshold={summary.belowThreshold} flagged={summary.flagged} \
    official_checked={summary.officialChecked} official_passed={summary.officialPassed} \
    official_failed={summary.officialFailed} cached={summary.cached} unknown={summary.unknown}"
  for r in reports do
    if r.status == "official_failed" then
      IO.eprintln s!"paperlean: official Lean ({officialToolchainSpec}) rejected {r.module}:"
      for d in r.officialDiagnostics do
        IO.eprintln s!"  line {d.posLine}: {d.data}"
    else if r.status == "unknown" then
      IO.println s!"  unknown origin (no PaperLean heartbeat record): {r.module} \
        (re-run with --official-heartbeats=recheck, --official-heartbeats=rebuild, or --official-heartbeats=exact)"
  return if anyFailed then 1 else 0

end Lake.PaperLean.Heartbeats
