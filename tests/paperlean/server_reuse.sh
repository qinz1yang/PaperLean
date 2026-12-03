# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Tests where `lean` may reuse results (`Lean.PaperLean.Speculation.onElabThread`): in the frontend of
# the command-line `lean`, the first of its process, and in no other frontend. Not in the language
# server's worker, where an elaboration after an edit may run while a cancelled one still does, nor in
# a frontend that a command or a program starts, also one that does not go through
# `Lean.Elab.runFrontend` (`Lean.Elab.process`), which turns reuse off from there on, with a message.

export PAPERLEAN_REUSE=1

# Reuse is suspended in PaperLean on Lean v4.36.0 (`Lean.PaperLean.Speculation.reuse` is `false` whatever is asked, see
# its docstring), so no thread is ever one that may reuse (`onElabThread` is `false` also in the command-line
# frontend) and no frontend has a reuse to turn off, so none says so. While REUSE_SUSPENDED=1 this test checks that
# (nothing reuses anywhere, and the notice that a further frontend turns reuse off is not printed); with
# REUSE_SUSPENDED=0 (reuse back on) the original expectations run.
REUSE_SUSPENDED=1
if [ "$REUSE_SUSPENDED" = 1 ]; then first=false; else first=true; fi

cd "$TMP_DIR"
cat > Server.lean <<'EOF2'
import Lean
#eval Lean.PaperLean.Speculation.onElabThread
--^ collectDiagnostics
EOF2
lean Server.lean > cmdline.out 2>&1 || fail "Server.lean failed: $(cat cmdline.out)"
grep -qx "$first" cmdline.out || fail "the command-line lean: expected onElabThread = $first: $(cat cmdline.out)"
lean -Dlinter.all=false --run "$(dirname "$FILE")/../server_interactive/run_test.lean" Server.lean \
  > server.out 2>&1 || fail "the server test failed: $(cat server.out)"
grep -q '"message": "false' server.out || fail "the server reuses: $(cat server.out)"

# a frontend that a command starts
cat > Nested.lean <<'EOF2'
import Lean
open Lean Elab Command
#eval Lean.PaperLean.Speculation.onElabThread
#eval show CommandElabM Unit from do
  let (_, msgs) ← Lean.Elab.process "#eval Lean.PaperLean.Speculation.onElabThread" (← getEnv) {}
    "Inner.lean"
  for m in msgs.toList do IO.println s!"inner: {← m.data.toString}"
#eval Lean.PaperLean.Speculation.onElabThread
EOF2
printf "$first\ninner: false\nfalse\n" > nested.expected
lean Nested.lean > nested.out 2> nested.err || fail "Nested.lean failed: $(cat nested.out nested.err)"
# (a message may end with a line break)
grep -v '^$' nested.out > nested.lines
$DIFF -- nested.expected nested.lines || fail "a frontend that a command starts reuses"
if [ "$REUSE_SUSPENDED" = 1 ]; then
  ! grep -q "PaperLean: a further frontend" nested.err || fail "Nested.lean says reuse is turned off, which was never on: $(cat nested.err)"
else
  grep -qx "PaperLean: a further frontend in this process (Inner.lean): reuse of results and its oracle are off from here on" nested.err ||
    fail "Nested.lean did not say that reuse is off: $(cat nested.err)"
fi

# a frontend that a program starts after the module's elaboration
cat > Driver.lean <<'EOF2'
import Lean
open Lean Elab
unsafe def main : IO Unit := do
  IO.println s!"main: {← Lean.PaperLean.Speculation.onElabThread}"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Lean }] {} (loadExts := true)
  let (_, msgs) ← Lean.Elab.process "#eval Lean.PaperLean.Speculation.onElabThread" env {}
    "Driven.lean"
  for m in msgs.toList do IO.println s!"inner: {← m.data.toString}"
EOF2
printf 'main: false\ninner: false\n' > driver.expected
lean --run Driver.lean > driver.out 2> driver.err || fail "Driver.lean failed: $(cat driver.out driver.err)"
grep -v '^$' driver.out > driver.lines
$DIFF -- driver.expected driver.lines || fail "a frontend that a program starts reuses"
if [ "$REUSE_SUSPENDED" = 1 ]; then
  ! grep -q "PaperLean: a further frontend" driver.err || fail "Driver.lean says reuse is turned off, which was never on: $(cat driver.err)"
else
  grep -qx "PaperLean: a further frontend in this process (Driven.lean): reuse of results and its oracle are off from here on" driver.err ||
    fail "Driver.lean did not say that reuse is off: $(cat driver.err)"
fi
