# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Tests the fork servers of `paperlean build` (`src/lake/Lake/PaperLean/Server.lean`): the build's compiles are served
# by a server started with exactly their variables (`lean --paperlean-serve`), and the outputs and diagnostics are
# byte-identical to the build without servers (`PAPERLEAN_LEAN_SERVE=0`); plain `lake build` starts no server; when a
# mid-build preparation changes the compiles' variables, the later compiles go to a second server, still with the
# outputs of the build without servers. `PAPERLEAN_SERVE_LOG=1` puts the servers' logs on the build's error output.
case "$(uname -s)" in Linux) ;; *) return 0 ;; esac

WS="$(cd "$TMP_DIR" && pwd -P)/ws"
DEP="$TMP_DIR/dep"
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
prev=A0Tactic
for i in 1 2 3 4; do
  printf 'import Dep.%s\nexample : %d = %d := by dep_tac\ntheorem dep_t%d : %d + 0 = %d := by simp\n' \
    "$prev" "$i" "$i" "$i" "$i" "$i" > "$DEP/Dep/B$i.lean"
  prev=B$i
done
printf 'import Dep.B4\n#eval (1 : Nat) + 1\n' > "$DEP/Dep.lean"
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
run lake paperlean prepare
cp .lake/paperlean/env.json "$TMP_DIR/env.initial"
printf 'import Dep\ndef rootValue : Nat := 0\n' > Root.lean

outputs() {
  (cd "$TMP_DIR" && for d in dep/.lake/build ws/.lake/build; do
    [ -d "$d" ] && find "$d" -type f \
      \( -name '*.olean' -o -name '*.olean.server' -o -name '*.olean.private' -o -name '*.ilean' -o -name '*.c' \) || true
  done | sort)
}
clean() {
  rm -rf .lake/build "$DEP/.lake/build" .lake/paperlean-heartbeats.paperlean
  rm -f .lake/paperlean-times.paperlean*
  cp "$TMP_DIR/env.initial" .lake/paperlean/env.json
}
diagnostics() { grep -E 'warning:|error:|info:' "$1" | grep -v -e 'paperlean' -e 'mid-build' | sort || true; }
hb_files() {
  [ -d .lake/paperlean-heartbeats.paperlean ] &&
    find .lake/paperlean-heartbeats.paperlean -maxdepth 1 -type f -name '*.json' -printf '%f\n' | sort || true
}
same_outputs() {
  [ "$(cd "$TMP_DIR" && find ref -type f | sed 's|^ref/||' | sort)" = "$(outputs)" ] ||
    fail "$1: the file set differs from the build without servers"
  for f in $(cd "$TMP_DIR" && find ref -type f | sed 's|^ref/||'); do
    cmp -s "$TMP_DIR/ref/$f" "$TMP_DIR/$f" || fail "$1: $f differs from the build without servers"
  done
  diagnostics "$CAPTURED.out.produced" > "$TMP_DIR/$1.diagnostics"
  $DIFF -- "$TMP_DIR/ref.diagnostics" "$TMP_DIR/$1.diagnostics" || fail "$1: the diagnostics differ"
}
same_heartbeats() {
  [ "$(hb_files)" = "$(cat "$TMP_DIR/ref.hb.list")" ] ||
    fail "$1: heartbeat file set differs from unserved build"
  python3 -I - "$TMP_DIR/ref-hb" ".lake/paperlean-heartbeats.paperlean" "$1" <<'PY'
import json, pathlib, sys
ref_d, got_d, label = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2]), sys.argv[3]
ref_files = sorted(p.name for p in ref_d.glob("*.json"))
assert len(ref_files) == 7, f"{label}: expected 7 heartbeat files, got {len(ref_files)}"
for name in ref_files:
    a = json.load(open(ref_d / name))
    b = json.load(open(got_d / name))
    for k in ("format", "module", "traceHash", "paperlean", "build", "githash"):
        assert a.get(k) == b.get(k), f"{label}/{name}: field {k} differs: {a.get(k)} vs {b.get(k)}"
    def by_decl(rec):
        decls = rec.get("decls")
        assert isinstance(decls, list) and len(decls) > 0, f"{label}/{name}: empty decls"
        out = {}
        for d in decls:
            k = (d["name"], d["line"], d["col"], d["endLine"], d["endCol"])
            out.setdefault(k, []).append((d["used"], d["max"]))
        for k in out:
            out[k].sort()
        return out
    ad, bd = by_decl(a), by_decl(b)
    assert set(ad.keys()) == set(bd.keys()), f"{label}/{name}: decl keys differ: {set(ad) ^ set(bd)}"
    for k in ad:
        assert len(ad[k]) == len(bd[k]), f"{label}/{name}: decl {k} count differs"
        # Async `paperlean build` (`Elab.async = true`) verifies heartbeat file plumbing, declaration keys,
        # recorded limits (`max`), and nonempty counts; exact `(used, max)` equality (zero tolerance + `+1`
        # negative control) is enforced on the deterministic `-DElab.async=false` fixture in `lean_server.sh`.
        for (ua, ma), (ub, mb) in zip(ad[k], bd[k]):
            assert ma == mb, f"{label}/{name}: decl {k} max differs: {ma} vs {mb}"
            assert ua > 0 and ub > 0, f"{label}/{name}: decl {k} non-positive heartbeats: {ua} vs {ub}"
PY
}
servers_left() {
  local sock found=0
  for sock in $(sed -n 's/.*paperlean-serve: listening on //p' "$CAPTURED.out.produced"); do
    found=1
    if pgrep -f -- "--paperlean-serve $sock" > /dev/null 2>&1; then return 0; fi
    if [ -e "$sock" ]; then return 0; fi
  done
  [ "$found" = 1 ] || fail "servers_left: no listening socket found in build output"
  return 1
}

# Default `paperlean build` (opt-in OFF by default): starts NO server, records all 7 heartbeat files.
clean
capture env -u PAPERLEAN_LEAN_SERVE PAPERLEAN_MIDBUILD=0 PAPERLEAN_SERVE_LOG=1 lake paperlean build +Root
! grep -q 'paperlean-serve:' "$CAPTURED.out.produced" || fail "default paperlean build unexpectedly started a server"
for f in $(outputs); do mkdir -p "$TMP_DIR/ref/$(dirname "$f")"; cp "$TMP_DIR/$f" "$TMP_DIR/ref/$f"; done
diagnostics "$CAPTURED.out.produced" > "$TMP_DIR/ref.diagnostics"
hb_files > "$TMP_DIR/ref.hb.list"
mkdir -p "$TMP_DIR/ref-hb"
cp .lake/paperlean-heartbeats.paperlean/*.json "$TMP_DIR/ref-hb/"

# `PAPERLEAN_LEAN_SERVE=0` overrides `--serve`: still starts NO server.
clean
capture env PAPERLEAN_LEAN_SERVE=0 PAPERLEAN_MIDBUILD=0 PAPERLEAN_SERVE_LOG=1 lake paperlean build --serve +Root
! grep -q 'paperlean-serve:' "$CAPTURED.out.produced" || fail "PAPERLEAN_LEAN_SERVE=0 with --serve started a server"

# Opted-in via PAPERLEAN_LEAN_SERVE=1: one server serves all 7 modules (despite per-module heartbeat vars & native stats).
clean
capture env PAPERLEAN_LEAN_SERVE=1 PAPERLEAN_MIDBUILD=0 PAPERLEAN_SERVE_LOG=1 lake paperlean build +Root
[ "$(grep -c 'paperlean-serve: listening on' "$CAPTURED.out.produced")" = 1 ] ||
  fail "not exactly one server: $(grep 'paperlean-serve' "$CAPTURED.out.produced")"
[ "$(grep -c 'paperlean-serve: forked child' "$CAPTURED.out.produced")" = 7 ] ||
  fail "not every compile was served: $(grep 'paperlean-serve' "$CAPTURED.out.produced")"
! grep -q 'refused request' "$CAPTURED.out.produced" || fail "a request was refused: $(grep refused "$CAPTURED.out.produced")"
same_outputs served-env
same_heartbeats served-env
sleep 1
! servers_left || fail "a server outlived the build"

# Opted-in via `--serve`: same exact serving.
clean
capture env -u PAPERLEAN_LEAN_SERVE PAPERLEAN_MIDBUILD=0 PAPERLEAN_SERVE_LOG=1 lake paperlean build --serve +Root
[ "$(grep -c 'paperlean-serve: listening on' "$CAPTURED.out.produced")" = 1 ] ||
  fail "--serve: not exactly one server: $(grep 'paperlean-serve' "$CAPTURED.out.produced")"
[ "$(grep -c 'paperlean-serve: forked child' "$CAPTURED.out.produced")" = 7 ] ||
  fail "--serve: not every compile was served: $(grep 'paperlean-serve' "$CAPTURED.out.produced")"
! grep -q 'refused request' "$CAPTURED.out.produced" || fail "--serve: a request was refused: $(grep refused "$CAPTURED.out.produced")"
same_outputs served-flag
same_heartbeats served-flag
sleep 1
! servers_left || fail "a server outlived the --serve build"

# Plain `lake build` starts no server even with PAPERLEAN_LEAN_SERVE=1.
clean
capture env PAPERLEAN_LEAN_SERVE=1 PAPERLEAN_SERVE_LOG=1 lake build +Root
! grep -q 'paperlean-serve:' "$CAPTURED.out.produced" || fail "plain lake build started a server"

# With a mid-build preparation (after 3 of dep's 6 modules) and serving opted in: compiles after preparation have
# updated prepared-data variables, so they go to a second server, with identical outputs.
clean
capture env PAPERLEAN_LEAN_SERVE=1 PAPERLEAN_MIDBUILD=1 PAPERLEAN_MIDBUILD_MIN=2 PAPERLEAN_MIDBUILD_DIV=2 \
  PAPERLEAN_SCHEDULE_SLOTS=1 PAPERLEAN_MIDBUILD_OVERLAP=0 PAPERLEAN_SERVE_LOG=1 lake paperlean build +Root
check_out_contains "paperlean: mid-build prepared dep"
[ "$(grep -c 'paperlean-serve: listening on' "$CAPTURED.out.produced")" = 2 ] ||
  fail "not two servers around the preparation: $(grep 'paperlean-serve' "$CAPTURED.out.produced")"
! grep -q 'refused request' "$CAPTURED.out.produced" || fail "a request was refused: $(grep refused "$CAPTURED.out.produced")"
same_outputs midbuild
sleep 1
! servers_left || fail "a server outlived the build"
