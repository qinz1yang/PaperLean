# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Tests the overlapped mid-build preparation (`src/lake/Lake/PaperLean/MidBuild.lean`, on by default for a dependency
# package, `PAPERLEAN_MIDBUILD_OVERLAP=0` turns it off): once the preparation has listed and hashed the files that it
# reads, the build's compiles resume beside it; a module that the build finishes meanwhile is not the preparation's
# (its list stays fixed, the lists that it hashed, `PrepareOptions.onInputsFixed`); the build's later `lean` processes
# get the new data once it is published (all data variables at once, `BuildData.Session.dataVars`); and the outputs
# are byte-identical to the build without
# the feature. `Dep.B4` waits for the file `go`, which the test creates only after the preparation was published, so
# that the order is fixed: A0Tactic, B1, B2 (the cut), B3 beside the preparation, then B4 and Dep after it.

WS="$(cd "$TMP_DIR" && pwd -P)/ws"
DEP="$TMP_DIR/dep"
GO="$(cd "$TMP_DIR" && pwd -P)/go"
mkdir -p "$WS" "$DEP/Dep"
cat > "$DEP/lakefile.toml" <<'END'
name = "dep"
defaultTargets = ["Dep"]
[[lean_lib]]
name = "Dep"
globs = ["Dep.+", "Dep"]
END
cat > "$DEP/Dep/A0Tactic.lean" <<'END'
import Lean
open Lean Elab Tactic
elab "dep_tac" : tactic => do
  evalTactic (← `(tactic| decide))
END
cat > "$DEP/Dep/B1.lean" <<'END'
import Dep.A0Tactic
def b1 : Nat := 1
example : 1 = 1 := by dep_tac
END
cat > "$DEP/Dep/B2.lean" <<'END'
import Dep.B1
def b2 : Nat := b1 + 1
END
cat > "$DEP/Dep/B3.lean" <<'END'
import Dep.B2
example : 2 = 2 := by dep_tac
END
cat > "$DEP/Dep/B4.lean" <<END
import Dep.B3
#eval show IO Unit from do
  while !(← System.FilePath.pathExists "$GO") do IO.sleep 50
example : 3 = 3 := by dep_tac
END
cat > "$DEP/Dep.lean" <<'END'
import Dep.B4
#eval show IO Unit from do
  let packs := (← IO.getEnv "LEAN_OLEAN_PACK").getD ""
  IO.println s!"midbuild-probe packs={packs.contains "bind/dep-"}"
END
cd "$WS"
cat > lakefile.toml <<'END'
name = "root"
defaultTargets = ["Root"]
[[require]]
name = "dep"
path = "../dep"
[[lean_lib]]
name = "Root"
END
printf 'def rootValue : Nat := 0\n' > Root.lean

outputs() {
  (cd "$TMP_DIR" && for d in dep/.lake/build ws/.lake/build; do
    [ -d "$d" ] && find "$d" -type f \
      \( -name '*.olean' -o -name '*.olean.server' -o -name '*.olean.private' -o -name '*.ilean' -o -name '*.c' \) || true
  done | sort)
}
clean_outputs() {
  rm -rf .lake/build "$DEP/.lake/build"
  rm -f .lake/paperlean-times.paperlean*
}
diagnostics() { grep -E 'warning:|error:|info:' "$1" | grep -v -e 'mid-build' -e '^paperlean:' -e 'midbuild-probe' | sort || true; }

# (prepared before the package has built modules, as in a clean build; then root imports the dep umbrella, so
# that the cut is partial)
run lake paperlean prepare
cp .lake/paperlean/env.json "$TMP_DIR/env.initial"
printf 'import Dep\ndef rootValue : Nat := 0\n' > Root.lean

# The reference: the build without the feature (`go` exists, so nothing waits).
touch "$GO"
clean_outputs
capture env PAPERLEAN_MIDBUILD=0 PAPERLEAN_SCHEDULE_SLOTS=1 lake paperlean build +Root
check_out_contains "midbuild-probe packs=false"
for f in $(outputs); do mkdir -p "$TMP_DIR/ref/$(dirname "$f")"; cp "$TMP_DIR/$f" "$TMP_DIR/ref/$f"; done
diagnostics "$CAPTURED.out.produced" > "$TMP_DIR/ref.diagnostics"

# overlapped <log> [VAR=value ...]: the build with the feature in the background; `go` is created once the preparation
# has been published (or the build has ended), then the build is waited for
overlapped() {
  local log="$1" n rc=0; shift
  clean_outputs
  cp "$TMP_DIR/env.initial" .lake/paperlean/env.json
  rm -f "$GO"
  env PAPERLEAN_MIDBUILD=1 PAPERLEAN_MIDBUILD_MIN=2 PAPERLEAN_MIDBUILD_DIV=2 PAPERLEAN_SCHEDULE_SLOTS=1 "$@" \
    lake paperlean build +Root > "$log" 2>&1 &
  local pid=$!
  # (Lake's own output reaches the log only when it is flushed, so the signal is the published data itself: env.json
  # names a pack of dep; then a grace for the writer's switch of the build's data variables, which follows at once)
  for ((n = 0; n < 3000; n++)); do
    python3 -c 'import json,sys; d=json.load(open(".lake/paperlean/env.json")); sys.exit(0 if any(x["pkg"] == "dep" and x["pack"] for x in d["deps"]) else 1)' 2> /dev/null && break
    kill -0 "$pid" 2> /dev/null || break
    sleep 0.1
  done
  sleep 2
  touch "$GO"
  wait "$pid" || rc=$?
  [ "$rc" = 0 ] || fail "the build failed ($rc): $(cat "$log")"
}
same_outputs() {
  [ "$(cd "$TMP_DIR" && find ref -type f | sed 's|^ref/||' | sort)" = "$(outputs)" ] ||
    fail "$1: the file set differs from the build without the feature"
  for f in $(cd "$TMP_DIR" && find ref -type f | sed 's|^ref/||'); do
    cmp -s "$TMP_DIR/ref/$f" "$TMP_DIR/$f" || fail "$1: $f differs from the build without the feature"
  done
}

# With the overlap: the compiles resume before the data is published, what the build finishes beside the preparation
# is not in it, and Dep (compiled after the publication) reads the new pack.
LOG="$TMP_DIR/overlap.log"
overlapped "$LOG"
# (Lake prints a module's `Built` line later than it finished, and its output is buffered: the order of the log's
# lines says nothing about the cut, so the checks are on what the preparation reports and on what Dep read)
grep -q "compiles resume beside it" "$LOG" || fail "the compiles did not resume beside the preparation: $(cat "$LOG")"
# (the cut: A0Tactic..B2, or also B3 when its compile had its slot before the pause took effect; pack and native
# library hold the same list, whatever the build finished beside the preparation)
n=$(sed -n 's/.*mid-build prepared dep: \([0-9]*\) modules are packed.*/\1/p' "$LOG")
[ "$n" = 3 ] || [ "$n" = 4 ] || fail "the preparation holds ${n:-no} modules, not the 3 or 4 of the cut: $(cat "$LOG")"
if grep -q "mid-build prepared dep: $n modules are packed and a native library of" "$LOG"; then
  grep -q "mid-build prepared dep: $n modules are packed and a native library of $n modules" "$LOG" ||
    fail "the native library does not hold the $n modules of the pack: $(grep 'mid-build prepared' "$LOG")"
fi
grep -q 'midbuild-probe packs=true' "$LOG" || fail "Dep, compiled after the publication, did not read the pack: $(cat "$LOG")"
same_outputs overlap
diagnostics "$LOG" > "$TMP_DIR/overlap.diagnostics"
$DIFF -- "$TMP_DIR/ref.diagnostics" "$TMP_DIR/overlap.diagnostics" ||
  fail "the overlapped build's diagnostics differ from the build without the feature"

# Without the overlap: the build stays paused through the preparation (no resume message), with the same outputs.
LOG="$TMP_DIR/paused.log"
overlapped "$LOG" PAPERLEAN_MIDBUILD_OVERLAP=0
! grep -q "compiles resume beside it" "$LOG" || fail "PAPERLEAN_MIDBUILD_OVERLAP=0 resumed the compiles early"
grep -q 'mid-build prepared dep' "$LOG" || fail "the paused preparation was not published: $(cat "$LOG")"
same_outputs paused
