import Lean

/-!
Serial JSONL frontend for one immutable build generation. The native PaperLean
tools share command visitors. The separate Stock metadata worker can only read
the header and compiled import edges. Only the Stock CLI can attest.
-/
open Lean Elab Command Frontend System

namespace PlBatch

structure Frame where
  before : Frontend.State
  after : Frontend.State
  hb0 : Nat
  hb1 : Nat
  started : Nat
  elaborated : Nat

abbrev Visitor := ByteArray → Frame → Array String → IO (Array Json)

-- Bounded probe of *expanded* size. Never print an arbitrarily shared proof
-- along the cheap path. This does not build, hash or export a proof DAG.
def needsCompression (proof : Expr) : Bool := Id.run do
  let mut todo := [proof]
  for _ in [:256] do
    let e :: rest := todo | return false
    todo := match e with
      | .app f a | .lam _ f a _ | .forallE _ f a _ => f :: a :: rest
      | .letE _ t v b _ => t :: v :: b :: rest
      | .mdata _ b | .proj _ _ b => b :: rest
      | _ => rest
  return !todo.isEmpty

-- A single solved outer goal can be rendered in its own local context.
-- The caller provides ExtractInfo's existing term renderer and verifier.
def smallProof (t : TacticInfo)
    (render : MetavarContext → LocalContext → Expr → Expr → IO String) : IO String := do
  let [g] := t.goalsBefore | return ""
  if !t.goalsAfter.isEmpty then return ""
  let some d := t.mctxBefore.findDecl? g | return ""
  let m := t.mctxAfter
  let p := (instantiateMVarsCore m (.mvar g)).1
  let ty := (instantiateMVarsCore m d.type).1
  if p.hasMVar || p.hasLooseBVars || p.hasSorry || ty.hasMVar || needsCompression p then
    return ""
  render m d.lctx p ty

def collectDiagnostics (st : Command.State) : Command.State := Id.run do
  let mut messages := st.messages
  for task in st.snapshotTasks do
    for snap in task.get.getAll do messages := messages ++ snap.diagnostics.msgLog
  return { st with messages, snapshotTasks := #[] }

structure Session where
  -- Never use a module's final environment as the base of another module.
  bases : Std.HashMap String Environment := {}
  last? : Option (String × String × ByteArray × Array Frame) := none

private def field [FromJson α] (j : Json) (k : String) : IO α :=
  IO.ofExcept (j.getObjValAs? α k)

private def refJson (n : Name) : Json :=
  toJson (n.toString, n.components.map (·.toString (escape := false)))

private def headerInfo (setup : ModuleSetup) (text file : String) : IO Json := do
  let (imports, _, msgs) ← Elab.parseImports text (some file)
  let parsed ← Lean.parseImports' text file
  if msgs.hasErrors || imports != parsed.imports || text.startsWith "#lang" then
    throw <| IO.userError "unresolved module header"
  if let some overrides := setup.imports? then
    if overrides != imports then
      throw <| IO.userError "setup imports disagree with source"
  return Json.mkObj [("setup", toJson setup), ("roots", toJson (imports.map (refJson ·.module)))]

-- Return only detached strings. No loaded initializer can point into these
-- temporary, separately mapped metadata regions (see Lake.PaperLean.Heartbeats).
@[noinline] private def readParts (files : Array FilePath) :
    IO (String × Array CompactedRegion) := do
  let parts ← readModuleDataParts files
  let refs := parts.flatMap fun (d, _) => d.imports.map (refJson ·.module)
  return (String.ofList (toJson refs).compress.toList, parts.map (·.2))

private unsafe def edges (chains : Array (Array FilePath)) : IO Json := do
  let mut deps := #[]
  for chain in chains do
    let (text, regions) ← readParts chain
    for r in regions.reverse do r.free
    deps := deps.push (← IO.ofExcept (Json.parse text))
  return Json.arr deps

private unsafe def beginModule (state : IO.Ref Session) (setup : ModuleSetup)
    (ctx : Parser.InputContext) (generation : String) : IO (Frontend.State × Bool) := do
  let (stx, ps, msgs) ← Parser.parseHeader ctx
  let h : HeaderSyntax := ⟨stx⟩
  let imports := setup.imports?.getD h.imports
  let isMod := setup.isModule || h.isModule
  let opts := Lean.Elab.async.setIfNotSet setup.options.toOptions true
  let common := { setup with name := .anonymous, imports? := some imports, isModule := isMod }
  let key := (toJson (generation, common)).compress
  let cached := (← state.get).bases[key]?
  let base ← match cached with
    | some env => pure env
    | none =>
      for lib in setup.dynlibs do loadDynlib lib
      enableInitializersExecution
      let level : OLeanLevel :=
        if isMod then
          if Elab.inServer.get opts then .server else .exported
        else .private
      let env ← importModules (leakEnv := false) (loadExts := true) (level := level)
        imports opts 0 setup.plugins setup.importArts
      state.modify fun s => { s with bases := s.bases.insert key env }
      pure env
  let env := base.setMainModule setup.name |>.setModulePackage setup.package?
  let msgs := checkDeprecatedImports env imports opts ctx h.startPos msgs (some h)
  let msgs := checkModuleNamePortability setup.name ctx h.startPos msgs
  if msgs.hasErrors then throw <| IO.userError "invalid module header"
  let opts ← Language.Lean.reparseOptions opts
  let cs := { Command.mkState env msgs opts with infoState.enabled := true }
  return ({ commandState := cs, parserState := ps, cmdPos := ps.pos }, cached.isSome)

private def runCommands (collect : Bool) : FrontendM (Array Frame × Array Json) := do
  let mut frames := #[]
  let mut diagnostics := #[]
  let mut seen : Std.HashSet String := {}
  let mut done := false
  while !done do
    modify fun s => { s with commands := #[], commandState := { s.commandState with
      infoState := { s.commandState.infoState with trees := {} } } }
    let before ← get
    let started ← IO.monoMsNow
    let hb0 ← IO.getNumHeartbeats
    done ← Frontend.processCommand
    Frontend.setCommandState (collectDiagnostics (← Frontend.getCommandState))
    let hb1 ← IO.getNumHeartbeats
    let elaborated ← IO.monoMsNow
    let after ← get
    if collect then frames := frames.push ⟨before, after, hb0, hb1, started, elaborated⟩
    for msg in after.commandState.messages.toList do
      if msg.severity == .information then continue
      let entry := Json.mkObj [
        ("line", toJson msg.pos.line), ("col", toJson msg.pos.column),
        ("severity", toJson (if msg.severity == .error then "error" else "warning")),
        ("kind", toJson msg.data.kind.toString)]
      let k := entry.compress
      unless seen.contains k do
        seen := seen.insert k
        diagnostics := diagnostics.push entry
  return (frames, diagnostics)

private def visit (visitor? : Option Visitor) (raw : ByteArray)
    (frames : Array Frame) (decls : Array String) : IO Json := do
  let some visitor := visitor? | throw <| IO.userError "missing extractor visitor"
  let mut rows := #[]
  for f in frames do rows := rows ++ (← visitor raw f decls)
  return .arr rows

private unsafe def request (state : IO.Ref Session) (explicit? dag? : Option Visitor)
    (req : Json) : IO Json := do
  let op : String ← field req "op"
  if explicit?.isNone && dag?.isNone && op != "edges" && op != "header" then
    throw <| IO.userError "metadata-only worker"
  if op == "edges" then return ← edges (← field req "chains")
  if op == "dag" || op == "recheck" then
    let some (token, file, bytes, frames) := (← state.get).last?
      | throw <| IO.userError "no successful extraction"
    if token != (← field req "token") then throw <| IO.userError "stale snapshot"
    if op == "dag" then
      let names : Array String ← field req "decls"
      let all : Bool ← field req "all"
      if all != names.isEmpty then throw <| IO.userError "expected --decls or --force-export-dag"
      return ← visit dag? bytes frames names
    -- Advisory changed-command recheck. Resume at the first affected
    -- declaration, retaining only byte-identical, earlier commands.
    let text : String ← field req "text"
    let newBytes := text.crlfToLf.toUTF8
    let mut i := 0
    while h : i < min bytes.size newBytes.size do
      if bytes[i]! != newBytes[i]! then break
      i := i + 1
    let mut skip := 0
    for f in frames do
      if f.after.parserState.pos.byteIdx >= i then break
      skip := skip + 1
    let some f := frames[skip]? | throw <| IO.userError "invalid command range"
    if i < f.before.parserState.pos.byteIdx then throw <| IO.userError "header changed"
    let ctx := Parser.mkInputContext text file
    let ((_, diagnostics), _) ← ((runCommands false).run {inputCtx := ctx}).run f.before
    return Json.mkObj [("reusedCommands", toJson skip), ("diagnostics", toJson diagnostics)]
  let setup ← ModuleSetup.load (← field req "setup")
  let file : String ← field req "file"
  let text : String ← field req "text"
  if op == "header" then return ← headerInfo setup text file
  if op != "extract" && op != "check" then throw <| IO.userError "unknown operation"
  state.modify fun s => { s with last? := none }
  let ctx := Parser.mkInputContext text file
  let (initial, hit) ← beginModule state setup ctx (← field req "generation")
  let ((frames, diagnostics), _) ← ((runCommands (op == "extract")).run { inputCtx := ctx }).run initial
  let ok := !diagnostics.any fun d => (d.getObjVal? "severity").toOption == some (.str "error")
  let mut decls := Json.arr #[]
  if op == "extract" && ok then
    let token ← field req "token"
    let raw := text.crlfToLf.toUTF8
    decls ← visit explicit? raw frames (← field req "heartbeatDecls")
    state.modify fun s => { s with last? := some (token, file, raw, frames) }
  return Json.mkObj [("ok", toJson ok), ("importHit", toJson hit),
    ("diagnostics", toJson diagnostics), ("declarations", decls), ("commands", toJson frames.size)]

private def initPath : IO Unit := do
  let root ← match ← IO.getEnv "LEAN_SYSROOT" with
    | some root => pure (FilePath.mk root)
    | none => getBuildDir
  initSearchPath root (SearchPath.parse ((← IO.getEnv "PL_BATCH_PATH").getD ""))

/-- Use the same command frames, async diagnostics and parser byte coordinates as the
    JSONL worker. The adapter maps spans back to original UTF-8 before any edit. -/
unsafe def runFile (setupPath srcPath : String) (visitor : Visitor) (wanted : Array String)
    (formatName : String) (explicit : Bool) : IO Json := do
  initPath
  let setup ← ModuleSetup.load ⟨setupPath⟩
  let bytes ← IO.FS.readBinFile ⟨srcPath⟩
  let some input := String.fromUTF8? bytes | throw <| IO.userError "invalid source UTF-8"
  let ctx := Parser.mkInputContext input srcPath
  let state ← IO.mkRef ({} : Session)
  let (initial, _) ← beginModule state setup ctx ""
  let ((frames, diagnostics), final) ← ((runCommands true).run { inputCtx := ctx }).run initial
  if diagnostics.any (fun d => (d.getObjVal? "severity").toOption == some (.str "error")) then
    throw <| IO.userError s!"elaboration failed in {srcPath}: {Json.arr diagnostics}"
  let rows ← visit (some visitor) input.crlfToLf.toUTF8 frames wanted
  if !wanted.isEmpty then
    let names ← (← IO.ofExcept rows.getArr?).mapM fun j => field (α := String) j "name"
    unless names.toList.mergeSort == wanted.toList.mergeSort do
      throw <| IO.userError "requested declarations missing or duplicate"
  -- Hash the immutable bytes we parsed, including original CRLF and UTF-8.
  let sha ← IO.Process.output { cmd := "sha256sum" } (some input)
  if sha.exitCode != 0 || (← IO.FS.readBinFile ⟨srcPath⟩) != bytes then
    throw <| IO.userError s!"could not establish source digest for {srcPath}"
  let hash := ((sha.stdout.splitOn " ").headD "").trimAscii.toString
  if hash.length != 64 then throw <| IO.userError "invalid source digest"
  if explicit then
    if let some path ← IO.getEnv "PL_ADAPTER_OLEAN" then
      if !path.isEmpty then writeModule final.commandState.env ⟨path⟩
  let fields := [("format", toJson formatName), ("source_sha256", toJson hash),
      ("byte_coordinates", toJson "lean-crlfToLf-utf8/1"), ("declarations", rows)]
  return Json.mkObj (if explicit then ("diagnostics", Json.arr diagnostics) :: fields else fields)

unsafe def serve (explicit? dag? : Option Visitor) (args : List String) : IO UInt32 := do
  if !args.isEmpty then
    IO.println "Read newline-delimited JSON requests from stdin and emit PL_BATCH responses."
    return if args == ["--help"] then 0 else 2
  initPath
  let state ← IO.mkRef ({} : Session)
  let input ← IO.getStdin
  let output ← IO.getStdout
  let empty ← IO.FS.Stream.ofBuffer <$> IO.mkRef {}
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let response ← try
      let req ← IO.ofExcept <| Json.parse line
      let result ← IO.withStdin empty <| IO.withStdout (← IO.getStderr) <|
        request state explicit? dag? req
      pure <| Json.mkObj [("result", result)]
    catch e =>
      pure <| Json.mkObj [("error", toJson e.toString)]
    output.putStrLn ("PL_BATCH " ++ response.compress)
    output.flush
  return 0

end PlBatch
