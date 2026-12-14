# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Tests `vfork()` process spawning in `src/runtime/process.cpp`: verifies stdout/stderr capture,
# custom environment variables, working directory, non-zero exit codes, missing executable errors,
# and concurrent spawning from multiple tasks.

cd "$TMP_DIR"
cat > SpawnTest.lean <<'EOF'
def main : IO Unit := do
  -- 1. Basic stdout + custom env + cwd
  let out ← IO.Process.output {
    cmd := "/bin/sh"
    args := #["-c", "printf '%s|%s' \"$PL_VFORK_TEST\" \"$(pwd -P)\""]
    env := #[("PL_VFORK_TEST", some "hello_vfork")]
    cwd := some "/tmp"
  }
  if out.exitCode != 0 || out.stdout != "hello_vfork|/tmp" then
    throw <| IO.userError s!"unexpected basic output: rc={out.exitCode} out={repr out.stdout}"

  -- 2. Non-zero exit code + stderr
  let out2 ← IO.Process.output {
    cmd := "/bin/sh"
    args := #["-c", "echo err_line >&2; exit 7"]
  }
  if out2.exitCode != 7 || out2.stderr.trimAscii.toString != "err_line" then
    throw <| IO.userError s!"unexpected err output: rc={out2.exitCode} err={repr out2.stderr}"

  -- 3. Missing executable must fail (either IO error or non-zero exit code) without corrupting parent
  let mut failed := false
  try
    let out3 ← IO.Process.output { cmd := "/nonexistent_pl_vfork_bin_12345", args := #[] }
    if out3.exitCode != 0 then failed := true
  catch _ =>
    failed := true
  if !failed then
    throw <| IO.userError "missing executable unexpectedly succeeded with exit 0"

  -- 4. Concurrent spawns across tasks
  let mut tasks := #[]
  for i in [:16] do
    tasks := tasks.push (← IO.asTask do
      let r ← IO.Process.output { cmd := "/bin/echo", args := #[s!"task_{i}"] }
      if r.exitCode != 0 || r.stdout.trimAscii.toString != s!"task_{i}" then
        throw <| IO.userError s!"task {i} mismatch: {r.exitCode} {repr r.stdout}")
  for t in tasks do
    IO.ofExcept (← IO.wait t)

  IO.println "VFORK_SPAWN_OK"
EOF

lean --run SpawnTest.lean > vfork.out || fail "SpawnTest failed: $(cat vfork.out)"
grep -q "VFORK_SPAWN_OK" vfork.out || fail "missing VFORK_SPAWN_OK: $(cat vfork.out)"
