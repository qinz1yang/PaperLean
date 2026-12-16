# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Regression for the reason a refused `paperlean` command gives (`withDataLock`, Lake/PaperLean/Env.lean).
# Two separate lock probes named "a paperlean build is using the prepared data" when the holder had been
# another command that ended between them (`install.sh`'s commands started together failed so, 2026-12-16).
# Many processes loop over the real `withDataLock` / `withDataInUse`:
#   A. writers only, 8 x 3000 attempts released at once, started together: every refusal says another
#      command is changing the data (none names a build). Before the fix this named builds.
#   B. builds holding continuously and ONE writer: every refusal of the writer names a build;
#   C. writers and builds together: writers name either reason, builds only "another command"; nothing else.
# The build marker and gate side files stay, as the lock file does.
case "$(uname -s)" in Linux|Darwin) ;; *) return 0 ;; esac
unset ELAN_TOOLCHAIN LEAN_PATH LEAN_IMPORT_IMAGE LEAN_OLEAN_PACK PAPERLEAN_IMPORT PAPERLEAN_NATIVE_LIBS
DRIVER="$(dirname "$FILE")/lock_reason_race.lean"
D="$TMP_DIR/ws/.lake/paperlean"
mkdir -p "$TMP_DIR/ws/.lake" "$TMP_DIR/r"
field() { sed -n "s/.*\b$2=\([0-9]*\).*/\1/p" "$1"; }
run_all() { # waits for the given pids; fails if any failed
  for p in "$@"; do wait "$p" || fail "a driver process failed"; done
}
wait_ready() { # files...
  local waited=0
  for f in "$@"; do
    while [ ! -e "$f.ready" ]; do
      [ $waited -lt 2400 ] || fail "$PHASE: the drivers did not start within two minutes"
      sleep 0.05; waited=$((waited + 1))
    done
  done
}
start_builds() { # n
  rm -f "$TMP_DIR/stop"; BUILDS=()
  for i in $(seq "$1"); do
    lean --run "$DRIVER" build "$D" "$TMP_DIR/stop" "$TMP_DIR/r/$PHASE-b$i" > "$TMP_DIR/r/$PHASE-b$i.log" 2>&1 & BUILDS+=($!)
  done
  wait_ready $(for i in $(seq "$1"); do echo "$TMP_DIR/r/$PHASE-b$i"; done)
  sleep 0.5
}
stop_builds() { touch "$TMP_DIR/stop"; run_all "${BUILDS[@]}"; }

PHASE=A; W=()
for i in $(seq 8); do
  lean --run "$DRIVER" writer "$D" 3000 0 "$TMP_DIR/go-A" "$TMP_DIR/r/A-w$i" > "$TMP_DIR/r/A-w$i.log" 2>&1 & W+=($!)
done
wait_ready $(for i in $(seq 8); do echo "$TMP_DIR/r/A-w$i"; done); touch "$TMP_DIR/go-A"
run_all "${W[@]}"
for i in $(seq 8); do
  f="$TMP_DIR/r/A-w$i"; cat "$f"
  [ "$(field "$f" build)" = 0 ] || fail "A: a writer was told a build used the data, with no build running: $(cat "$f")"
  [ "$(field "$f" unknown)" = 0 ] || fail "A: unknown refusal: $(cat "$f")"
done

PHASE=B; start_builds 3
touch "$TMP_DIR/go-B"
lean --run "$DRIVER" writer "$D" 300 1 "$TMP_DIR/go-B" "$TMP_DIR/r/B-w1" > "$TMP_DIR/r/B-w1.log" 2>&1 || { cat "$TMP_DIR/r/B-w1.log"; fail "B: writer failed"; }
stop_builds
cat "$TMP_DIR/r/B-w1" "$TMP_DIR"/r/B-b?
[ "$(field "$TMP_DIR/r/B-w1" other)" = 0 ] || fail "B: the only writer was told another command changed the data: $(cat "$TMP_DIR/r/B-w1")"
[ "$(field "$TMP_DIR/r/B-w1" build)" -gt 0 ] || fail "B: the writer never met a build: $(cat "$TMP_DIR/r/B-w1")"
[ "$(field "$TMP_DIR/r/B-w1" unknown)" = 0 ] || fail "B: unknown refusal: $(cat "$TMP_DIR/r/B-w1")"
for f in "$TMP_DIR"/r/B-b?; do
  # (a build is refused, saying another command changes the data, while the writer holds the lock)
  [ "$(field "$f" ok)" -gt 0 ] && [ "$(field "$f" build)" = 0 ] && [ "$(field "$f" unknown)" = 0 ] ||
    fail "B: a build never used the data or was refused for a wrong reason: $(cat "$f")"
done

PHASE=C; start_builds 2; W=()
for i in $(seq 4); do
  lean --run "$DRIVER" writer "$D" 1000 0 "$TMP_DIR/go-C" "$TMP_DIR/r/C-w$i" > "$TMP_DIR/r/C-w$i.log" 2>&1 & W+=($!)
done
wait_ready $(for i in $(seq 4); do echo "$TMP_DIR/r/C-w$i"; done); touch "$TMP_DIR/go-C"
run_all "${W[@]}"; stop_builds
for f in "$TMP_DIR"/r/C-*; do
  case "$f" in *.log|*.ready) continue;; esac
  cat "$f"
  [ "$(field "$f" unknown)" = 0 ] || fail "C: unknown refusal: $(cat "$f")"
  case "$f" in *-b?) [ "$(field "$f" build)" = 0 ] || fail "C: a build was told a build used the data: $(cat "$f")";; esac
done
for s in lock lock-build lock-gate; do
  [ -f "$TMP_DIR/ws/.lake/paperlean-$s.paperlean" ] || fail "the side file paperlean-$s.paperlean is missing"
done
echo "LOCK-REASON-RACE-OK"
