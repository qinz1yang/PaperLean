/-
Copyright (c) 2026 PaperLean contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lake.PaperLean.Env
open System Lake.PaperLean

/-! Driver of `lock_reason_race.sh`: loops over the real `withDataLock` / `withDataInUse` of `dir` and counts
how each attempt ended, by the reason it gave.
  `writer <dir> <iterations> <hold-ms> <go-file> <out>`: `withDataLock`, holding it `hold-ms` (0: releasing at
  once, so that holders come and go as often as they can), starting when `go-file` exists.
  `build <dir> <stop-file> <out>`: `withDataInUse`, holding it about 3 ms, until `stop-file` exists.
Each writes `<out>.ready` when it is about to start. -/

def classify (msg : String) : String :=
  if (msg.splitOn "another paperlean command is changing the prepared data").length > 1 then "other"
  else if (msg.splitOn "a paperlean build is using the prepared data").length > 1 then "build"
  else "unknown"

def main (args : List String) : IO Unit := do
  let mut counts : Std.HashMap String Nat := {}
  let mut firstUnknown := ""
  match args with
  | ["writer", dir, n, hold, go, out] =>
    IO.FS.writeFile (out ++ ".ready") ""
    while !(← FilePath.pathExists go) do IO.sleep 1
    let hold := hold.toNat!.toUInt32
    for _ in [0:n.toNat!] do
      try
        withDataLock (m := IO) dir (if hold == 0 then pure () else IO.sleep hold)
        counts := counts.insert "ok" (counts.getD "ok" 0 + 1)
      catch e =>
        let c := classify (toString e)
        if c == "unknown" && firstUnknown.isEmpty then firstUnknown := toString e
        counts := counts.insert c (counts.getD c 0 + 1)
    IO.FS.writeFile out s!"ok={counts.getD "ok" 0} other={counts.getD "other" 0} build={counts.getD "build" 0} unknown={counts.getD "unknown" 0} {firstUnknown}\n"
  | ["build", dir, stop, out] =>
    IO.FS.writeFile (out ++ ".ready") ""
    while !(← FilePath.pathExists stop) do
      try
        withDataInUse (m := IO) dir fun why => do
          if let some why := why then throw (IO.userError s!"unexpected: {why}")
          IO.sleep 3
        counts := counts.insert "ok" (counts.getD "ok" 0 + 1)
      catch e =>
        let c := classify (toString e)
        if c == "unknown" && firstUnknown.isEmpty then firstUnknown := toString e
        counts := counts.insert c (counts.getD c 0 + 1)
    IO.FS.writeFile out s!"ok={counts.getD "ok" 0} other={counts.getD "other" 0} build={counts.getD "build" 0} unknown={counts.getD "unknown" 0} {firstUnknown}\n"
  | _ => throw (IO.userError "usage: writer <dir> <n> <hold-ms> <go> <out> | build <dir> <stop> <out>")
