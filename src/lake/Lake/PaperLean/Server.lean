/-
Copyright (c) 2026 PaperLean contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

prelude
public import Init.System.IO
import Lake.PaperLean.BuildSessions
import Lake.PaperLean.ServerHook
import Lake.PaperLean.Env

/-!
Opt-in fork servers for `paperlean build` (`lean --paperlean-serve`, `src/util/paperlean_server.cpp`): a compile that
a server serves skips `lean`'s start-up (it is a child the server forks after its initialization), with the same
outputs as a fresh `lean`. A server serves only requests whose initialization inputs equal its own (the whole
environment except server-control and post-fork per-module heartbeat variables, the working directory, umask,
resource limits, signal state, executable and loaded libraries); any other request, and any failure to reach it,
runs fresh in the client.

Fork serving is **off by default** in `paperlean build` (opt in via `PAPERLEAN_LEAN_SERVE=1` or `paperlean build
--serve`; `PAPERLEAN_LEAN_SERVE=0` always disables it). External orchestrators can also manage `lean
--paperlean-serve <socket>` directly and pass `PAPERLEAN_LEAN_SERVER=<socket>` to `lean`.

When enabled, this module maintains one server per `lean` executable and set of server-visible variables, started
with those variables in this process's working directory on first compile. A mid-build preparation changes the
variables (`Env.childDataVars`), so the next compile starts a fresh server. `beginServing` and `stopAll` bound the
servers' lifetime to `paperlean build` in this process.
-/

open System

namespace Lake.PaperLean.Server

structure Running where
  key : String
  sock : String
  pid : UInt32
  dir? : Option FilePath := none
  reap : IO Unit := pure ()

initialize servers : BuildMutex (Array Running) ← BuildMutex.new #[]

/-- Per-module variables read only after the fork point; stripping them lets one server serve every module
of a build while each child still receives its own `PAPERLEAN_HEARTBEATS_FILE` and `PAPERLEAN_HEARTBEATS_KEY`. -/
def isPerModulePostForkVar (name : String) : Bool :=
  name == "PAPERLEAN_HEARTBEATS_FILE" || name == "PAPERLEAN_HEARTBEATS_KEY" ||
  name == "PAPERLEAN_HEARTBEATS_OPTIONAL"

def serverEnvOf (env : Array (String × Option String)) : Array (String × Option String) :=
  env.filter fun (n, _) => !isPerModulePostForkVar n

/-- The key of a server: the executable and the server-visible variables, in order. -/
def keyOf (lean : FilePath) (env : Array (String × Option String)) : String :=
  (serverEnvOf env).foldl (init := lean.toString) fun k (n, v) => k ++ "\x00" ++ n ++ "=" ++ (v.getD "\x01")

/-- Whether this process serves its compiles: only between `beginServing` and `stopAll` (an opted-in
`paperlean build` in this process), so that a `lake` that a command spawns never starts servers that nothing would end. -/
initialize serving : IO.Ref Bool ← IO.mkRef false

def enabled : BaseIO Bool := serving.get

/-- Starts a server for `lean` with the server-visible variables of `env` and waits (at most 10 s) until its
socket exists; `none` if it does not start. -/
def start (lean : FilePath) (env : Array (String × Option String)) (key : String) : IO (Option Running) := do
  -- (a fresh directory of the system's temporary directory, `TMPDIR`: a socket path has at most 107 bytes)
  let dir ← IO.FS.createTempDir
  let sock := dir / "s"
  -- (its log, `PAPERLEAN_SERVE_LOG=1`, on the build's standard error; otherwise nothing of it is seen)
  let logging := (← IO.getEnv "PAPERLEAN_SERVE_LOG").isSome
  let stderrCfg : IO.Process.Stdio := if logging then .inherit else .null
  let child ← try
    IO.Process.spawn {
      cmd := lean.toString, args := #["--paperlean-serve", sock.toString], env := serverEnvOf env,
      stdin := .null, stdout := .null, stderr := stderrCfg }
  catch e =>
    discard <| (IO.FS.removeDirAll dir).toBaseIO
    throw e
  let reap : IO Unit := do
    for _ in [:100] do
      if (← child.tryWait.toBaseIO).toOption.join.isSome then return
      IO.sleep 50
    try child.kill catch _ => pure ()
    discard <| child.wait.toBaseIO
  for _ in [:200] do
    if ← sock.pathExists then
      return some { key, sock := sock.toString, pid := child.pid, dir? := some dir, reap }
    if (← child.tryWait).isSome then
      discard <| (IO.FS.removeDirAll dir).toBaseIO
      return none
    IO.sleep 50
  try child.kill catch _ => pure ()
  discard <| child.wait.toBaseIO
  discard <| (IO.FS.removeDirAll dir).toBaseIO
  return none

/-- The socket of the server for `lean` and the variables `env` of a compile, started if needed; `none` if serving
is off or no server can run (the compile then runs fresh). -/
public def socketFor (lean : FilePath) (env : Array (String × Option String)) : BaseIO (Option String) := do
  unless ← enabled do return none
  let key := keyOf lean env
  let r ← (servers.atomically do
    let all ← get
    if let some s := all.find? (·.key == key) then return some s.sock
    match ← (start lean env key).toBaseIO with
    | .ok (some s) => set (all.push s); return some s.sock
    | _ =>
      -- (a key without a server: an entry with an empty socket, so that it is not tried again)
      set (all.push { key, sock := "", pid := 0 }); return none : BaseIO _)
  return r.filter (!·.isEmpty)

/-- Enables fork servers for compiles of this process's build when opted in (`explicit = true` from `--serve`, or
`PAPERLEAN_LEAN_SERVE=1`), unless `PAPERLEAN_LEAN_SERVE=0`. Off by default; plain `lake build` never calls this. -/
public def beginServing (explicit : Bool := false) : BaseIO Unit := do
  let envVal ← IO.getEnv "PAPERLEAN_LEAN_SERVE"
  if envVal == some "0" then
    serving.set false
    ServerHook.clear
  else if explicit || envVal == some "1" then
    serving.set true
    ServerHook.install socketFor
  else
    serving.set false
    ServerHook.clear

/-- Ends the servers of this process (SIGTERM: a server waits for the compiles it forked, then exits). -/
public def stopAll : BaseIO Unit := do
  serving.set false
  ServerHook.clear
  let all ← servers.atomically do
    let all ← get
    set (#[] : Array Running)
    return all
  for s in all do
    if s.pid != 0 then
      discard <| (IO.Process.run { cmd := "kill", args := #["-TERM", toString s.pid] }).toBaseIO
  for s in all do
    if s.pid != 0 then
      discard <| s.reap.toBaseIO
    if let some dir := s.dir? then
      discard <| (IO.FS.removeDirAll dir).toBaseIO

end Lake.PaperLean.Server
