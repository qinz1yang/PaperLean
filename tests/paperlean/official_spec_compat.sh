# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Regression test for official-built downstream code running under PaperLean (NameSet.toList
# repro: official v4.36.0 reuses `SineQuaNon.sineQuaNon.go.spec_6` from the shipped library).
# Tests:
# 1. Candidate library IR exposes `sineQuaNon.go.spec_6` and `spec_8` (always runs).
# 2. With official Lean v4.36.0 present:
#    - All four build x run combinations (`off->off`, `off->pl`, `pl->off`, `pl->pl`) print ``[`a, `b]``
#      without prepared data, after full `paperlean prepare`, and after `paperlean prepare --no-native`.
#    - Full prepare positively proves `Helper` is included in `helper_pkg`'s native library (rejecting
#      `left out` / `Skipping` / `0 modules`) and actually loaded natively at runtime via
#      `PAPERLEAN_IMPORT_TIMING=1` (`native libs=1 modules=1 ... verified=1`) and
#      `PAPERLEAN_NATIVE_STATS` (zero fallback rows for `Helper`), both direct and on Linux through
#      the fork-server (N4) path (`lean --paperlean-serve` / `PAPERLEAN_LEAN_SERVER`).
#    - Negative fixture: a workspace where `paperlean prepare` leaves `Helper` out (`0 modules, 1 left out`)
#      while interpretation still prints ``[`a, `b]`` must be rejected by both native-inclusion and
#      native-use assertions.
#    - Step 2f: the IR of `Std.Http.Server.Connection.buildPollSources._redArg` and its closures
#      `_lam_0` / `_lam_5` in PaperLean's shipped library is byte-identical to official's (no
#      permuted captures or constructor fields under official's names).

case "$(uname -s)" in Linux|Darwin) ;; *) return 0 ;; esac

cd "$TMP_DIR"
ROOT="$(pwd -P)"
PL_LEAN="$(command -v lean)"
[ -x "$PL_LEAN" ] || fail "cannot find lean on PATH"
PL_TC="$("$PL_LEAN" --print-prefix)"
[ -x "$PL_TC/bin/paperlean" ] || fail "cannot find paperlean in $PL_TC/bin"
[ -x "$PL_TC/bin/lake" ] || fail "cannot find lake in $PL_TC/bin"

# 1. Direct IR check helper: official's SineQuaNon specializations must exist in PaperLean's shipped library.
check_ir_specs() {
  cat > CheckIR.lean <<'EOF'
import Lean
open Lean
#eval show IO Unit from do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Lean.LibrarySuggestions.SineQuaNon }] {}
  let base := Name.num (`Std.DTreeMap.Internal.Impl.foldrM._at_._private.Lean.LibrarySuggestions.SineQuaNon) 0
  let goName := base |>.str "Lean" |>.str "LibrarySuggestions" |>.str "SineQuaNon" |>.str "sineQuaNon" |>.str "go"
  for nm in [goName.str "spec_6", goName.str "spec_8"] do
    match IR.findEnvDecl env nm with
    | some _ => pure ()
    | none => throw <| IO.userError s!"missing official library specialization in IR: {nm}"
  IO.println "IR-SPEC-OK"
EOF
  env -u LEAN_PATH -u LEAN_SYSROOT -u PAPERLEAN_DATA -u PAPERLEAN_DATA_ID \
      -u LEAN_OLEAN_PACK -u LEAN_IMPORT_IMAGE -u PAPERLEAN_NATIVE_LIBS \
      "$PL_TC/bin/lean" -j1 CheckIR.lean > check_ir.out 2>&1 ||
    fail "CheckIR failed: $(cat check_ir.out)"
  grep -qx "IR-SPEC-OK" check_ir.out || fail "unexpected CheckIR output: $(cat check_ir.out)"
}

# Locate official Lean v4.36.0.
OFFICIAL_TC=""
if [ -n "${OFFICIAL_LEAN_TOOLCHAIN:-}" ]; then
  [ -x "$OFFICIAL_LEAN_TOOLCHAIN/bin/lean" ] && [ -x "$OFFICIAL_LEAN_TOOLCHAIN/bin/lake" ] ||
    fail "OFFICIAL_LEAN_TOOLCHAIN=$OFFICIAL_LEAN_TOOLCHAIN is missing bin/lean or bin/lake"
  OFFICIAL_TC="$OFFICIAL_LEAN_TOOLCHAIN"
elif [ -x "${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.36.0/bin/lean" ]; then
  OFFICIAL_TC="${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.36.0"
fi
if [ -z "$OFFICIAL_TC" ]; then
  check_ir_specs
  echo "SKIP: official Lean v4.36.0 not found (IR-SPEC-OK verified)"
  return 0
fi

SOCK_DIR=""
kill_servers() {
  [ -n "$SOCK_DIR" ] || return 0
  local d c
  for d in /proc/[0-9]*; do
    c="$(tr '\0' ' ' 2>/dev/null < "$d/cmdline")" || continue
    case "$c" in *"--paperlean-serve $SOCK_DIR/"*) kill -KILL "${d#/proc/}" 2>/dev/null || true ;; esac
  done
  rm -rf "$SOCK_DIR"
}
trap 'kill_servers' EXIT

EXPECTED='[`a, `b]'
HOME_DIR="$ROOT/home"
CACHE_DIR="$ROOT/plcache"
mkdir -p "$HOME_DIR" "$CACHE_DIR"

SHLIB_EXT="so"
[ "$(uname -s)" = "Darwin" ] && SHLIB_EXT="dylib"

make_ws() {
  local dir="$1" builder_tc="$2" extra_helper="${3:-}"
  rm -rf "$dir"
  mkdir -p "$dir/.lake/packages/helper_pkg/src"
  cat > "$dir/.lake/packages/helper_pkg/lakefile.toml" <<'EOF'
name = "helper_pkg"
defaultTargets = ["Helper"]
srcDir = "src"
[[lean_lib]]
name = "Helper"
EOF
  cat > "$dir/.lake/packages/helper_pkg/src/Helper.lean" <<EOF
import Lean
open Lean
${extra_helper}
def namesOf (s : NameSet) : List Name := s.toList
EOF
  cat > "$dir/lakefile.toml" <<'EOF'
name = "main_pkg"
defaultTargets = ["Main"]
[[require]]
name = "helper_pkg"
path = ".lake/packages/helper_pkg"
[[lean_lib]]
name = "Main"
EOF
  cat > "$dir/Main.lean" <<'EOF'
import Helper
open Lean
#eval namesOf (NameSet.empty.insert `a |>.insert `b)
EOF
  (
    cd "$dir/.lake/packages/helper_pkg"
    env -u LD_LIBRARY_PATH -u DYLD_LIBRARY_PATH -u LEAN_SYSROOT -u LEAN_PATH -u ELAN_TOOLCHAIN \
        -u PAPERLEAN_DATA -u PAPERLEAN_DATA_ID -u LEAN_OLEAN_PACK -u LEAN_IMPORT_IMAGE -u PAPERLEAN_NATIVE_LIBS \
        -u PAPERLEAN_LEAN_SERVER -u PAPERLEAN_LEAN_SERVER_RUSAGE -u PAPERLEAN_NATIVE_STATS \
        HOME="$HOME_DIR" PATH="$builder_tc/bin:/usr/bin:/bin" \
        "$builder_tc/bin/lake" build Helper
  ) > "$dir/build.log" 2>&1 || fail "lake build Helper failed with $builder_tc: $(cat "$dir/build.log")"
}

check_output() {
  local label="$1" out="$2"
  [ "$out" = "$EXPECTED" ] || fail "[$label] expected '$EXPECTED', got: $out"
}

run_plain() {
  local label="$1" ws="$2" runner_tc="$3" out
  out="$(
    cd "$ws" &&
    env -u LD_LIBRARY_PATH -u DYLD_LIBRARY_PATH -u LEAN_SYSROOT -u LEAN_PATH -u ELAN_TOOLCHAIN \
        -u PAPERLEAN_DATA -u PAPERLEAN_DATA_ID -u LEAN_OLEAN_PACK -u LEAN_IMPORT_IMAGE -u PAPERLEAN_NATIVE_LIBS \
        -u PAPERLEAN_LEAN_SERVER -u PAPERLEAN_LEAN_SERVER_RUSAGE -u PAPERLEAN_NATIVE_STATS \
        HOME="$HOME_DIR" PATH="$runner_tc/bin:/usr/bin:/bin" \
        LEAN_PATH="$ws/.lake/packages/helper_pkg/.lake/build/lib/lean:$runner_tc/lib/lean" \
        "$runner_tc/bin/lean" Main.lean 2>&1
  )" || fail "[$label] failed: $out"
  check_output "$label" "$out"
}

# Positive assertion (returns non-zero instead of calling `fail` so negative fixtures can test it):
# Helper must be included in helper_pkg's prepared native library (not left out / skipped) and
# `paperlean env --strict` must expose a real helper_pkg.paperlean manifest + shared library.
check_helper_native_prepared() {
  local ws="$1" prep_log="$2" native_libs manifest lib_file
  if grep -qE "left out|interpreted unless|Skipping |could not be built|no native library" "$prep_log"; then
    return 1
  fi
  if ! grep -qE "helper_pkg: 1 modules([^,0-9]|$)" "$prep_log"; then
    return 1
  fi
  native_libs="$(
    cd "$ws" &&
    env -u LD_LIBRARY_PATH -u DYLD_LIBRARY_PATH -u LEAN_SYSROOT -u LEAN_PATH -u ELAN_TOOLCHAIN \
        -u PAPERLEAN_DATA -u PAPERLEAN_DATA_ID -u LEAN_OLEAN_PACK -u LEAN_IMPORT_IMAGE -u PAPERLEAN_NATIVE_LIBS \
        -u PAPERLEAN_LEAN_SERVER -u PAPERLEAN_LEAN_SERVER_RUSAGE -u PAPERLEAN_NATIVE_STATS \
        HOME="$HOME_DIR" PATH="$PL_TC/bin:/usr/bin:/bin" \
        PAPERLEAN_CACHE_DIR="$CACHE_DIR" \
        "$PL_TC/bin/paperlean" env --strict -- sh -c 'printf "%s" "${PAPERLEAN_NATIVE_LIBS:-}"' 2>/dev/null
  )" || return 1
  [ -n "$native_libs" ] || return 1
  manifest=""
  local old_ifs="$IFS"
  IFS=:
  for entry in $native_libs; do
    case "$entry" in
      */helper_pkg.paperlean|helper_pkg.paperlean) manifest="$entry" ;;
    esac
  done
  IFS="$old_ifs"
  [ -n "$manifest" ] && [ -s "$manifest" ] || return 1
  lib_file="${manifest%.paperlean}.$SHLIB_EXT"
  [ -s "$lib_file" ] || return 1
  return 0
}

# Positive runtime assertion for direct runs:
# 1. `PAPERLEAN_IMPORT_TIMING=1` stderr MUST report `paperlean-timing native libs=1 modules=1 ... verified=1`
#    (proving `helper_pkg`'s native library was loaded and `Helper` was verified & used natively).
# 2. `PAPERLEAN_NATIVE_STATS` (with `PAPERLEAN_ROOT_PACKAGE=main_pkg`) MUST NOT record `Helper` as
#    left out, missing library, rejected, or otherwise falling back to interpretation.
check_helper_native_used_direct() {
  local timing_err="$1" stats="$2"
  grep -qE "paperlean-timing native libs=[1-9][0-9]* modules=[1-9][0-9]* .* verified=[1-9][0-9]*" "$timing_err" || return 1
  if [ -s "$stats" ] && grep -qE $'^native\tHelper\t' "$stats"; then
    return 1
  fi
  return 0
}

# Positive runtime assertion for served runs (`PAPERLEAN_IMPORT_TIMING` disables serving by design,
# so served runs verify `PAPERLEAN_NATIVE_STATS` with `PAPERLEAN_ROOT_PACKAGE=main_pkg` has zero
# fallback entries for `Helper`, paired with a negative served fixture proving left-out `Helper`
# DOES write `native\tHelper\tleft out` into `$stats`).
check_helper_native_used_served() {
  local stats="$1"
  if [ -s "$stats" ] && grep -qE $'^native\tHelper\t' "$stats"; then
    return 1
  fi
  return 0
}

prepare_ws() {
  local label="$1" ws="$2" prep_flag="$3" prep_log="$4"
  (
    cd "$ws"
    rm -rf .lake/paperlean "$CACHE_DIR"
    mkdir -p "$CACHE_DIR"
    env -u LD_LIBRARY_PATH -u DYLD_LIBRARY_PATH -u LEAN_SYSROOT -u LEAN_PATH -u ELAN_TOOLCHAIN \
        -u PAPERLEAN_DATA -u PAPERLEAN_DATA_ID -u LEAN_OLEAN_PACK -u LEAN_IMPORT_IMAGE -u PAPERLEAN_NATIVE_LIBS \
        -u PAPERLEAN_LEAN_SERVER -u PAPERLEAN_LEAN_SERVER_RUSAGE -u PAPERLEAN_NATIVE_STATS \
        HOME="$HOME_DIR" PATH="$PL_TC/bin:/usr/bin:/bin" \
        PAPERLEAN_CACHE_DIR="$CACHE_DIR" \
        "$PL_TC/bin/paperlean" prepare $prep_flag
  ) > "$prep_log" 2>&1 || fail "[$label] paperlean prepare failed: $(cat "$prep_log")"
}

run_prepared_pair() {
  local tag="$1" ws="$2" prep_flag="$3" prep_log stats timing_err out
  prep_log="$ws/prep_${tag//[^a-zA-Z0-9]/_}.log"
  stats="$ws/native_stats_${tag//[^a-zA-Z0-9]/_}.tsv"
  timing_err="$ws/timing_${tag//[^a-zA-Z0-9]/_}.err"
  rm -f "$stats" "$timing_err"
  prepare_ws "$tag" "$ws" "$prep_flag" "$prep_log"
  if [ -z "$prep_flag" ]; then
    check_helper_native_prepared "$ws" "$prep_log" ||
      fail "[$tag] Helper was not included in helper_pkg native library: $(cat "$prep_log")"
    out="$(
      cd "$ws" &&
      env -u LD_LIBRARY_PATH -u DYLD_LIBRARY_PATH -u LEAN_SYSROOT -u LEAN_PATH -u ELAN_TOOLCHAIN \
          -u PAPERLEAN_DATA -u PAPERLEAN_DATA_ID -u LEAN_OLEAN_PACK -u LEAN_IMPORT_IMAGE -u PAPERLEAN_NATIVE_LIBS \
          -u PAPERLEAN_LEAN_SERVER -u PAPERLEAN_LEAN_SERVER_RUSAGE \
          HOME="$HOME_DIR" PATH="$PL_TC/bin:/usr/bin:/bin" \
          PAPERLEAN_CACHE_DIR="$CACHE_DIR" PAPERLEAN_IMPORT_TIMING=1 \
          PAPERLEAN_ROOT_PACKAGE=main_pkg PAPERLEAN_NATIVE_STATS="$stats" \
          "$PL_TC/bin/paperlean" env --strict -- "$PL_TC/bin/lean" Main.lean 2>"$timing_err"
    )" || fail "[$tag->pl] prepared lean failed: $out $(cat "$timing_err")"
    check_output "$tag->pl" "$out"
    check_helper_native_used_direct "$timing_err" "$stats" ||
      fail "[$tag->pl] Helper was NOT loaded from prepared native library (timing: $(grep 'paperlean-timing native' "$timing_err" || echo '<none>'), stats: $(cat "$stats" 2>/dev/null || echo '<empty>'))"
  else
    out="$(
      cd "$ws" &&
      env -u LD_LIBRARY_PATH -u DYLD_LIBRARY_PATH -u LEAN_SYSROOT -u LEAN_PATH -u ELAN_TOOLCHAIN \
          -u PAPERLEAN_DATA -u PAPERLEAN_DATA_ID -u LEAN_OLEAN_PACK -u LEAN_IMPORT_IMAGE -u PAPERLEAN_NATIVE_LIBS \
          -u PAPERLEAN_LEAN_SERVER -u PAPERLEAN_LEAN_SERVER_RUSAGE -u PAPERLEAN_IMPORT_TIMING -u PAPERLEAN_NATIVE_STATS \
          HOME="$HOME_DIR" PATH="$PL_TC/bin:/usr/bin:/bin" \
          PAPERLEAN_CACHE_DIR="$CACHE_DIR" \
          "$PL_TC/bin/paperlean" env --strict -- "$PL_TC/bin/lean" Main.lean 2>&1
    )" || fail "[$tag->pl] prepared lean failed: $out"
    check_output "$tag->pl" "$out"
  fi
  # Official reader on the same prepared workspace (verifies prepared metadata does not break official Lean).
  run_plain "$tag->off" "$ws" "$OFFICIAL_TC"
}

make_ws "$ROOT/ws_off" "$OFFICIAL_TC"
make_ws "$ROOT/ws_pl"  "$PL_TC"

# 2a. All four combinations without prepared data.
run_plain "unprep: off->off" "$ROOT/ws_off" "$OFFICIAL_TC"
run_plain "unprep: off->pl"  "$ROOT/ws_off" "$PL_TC"
run_plain "unprep: pl->off"  "$ROOT/ws_pl"  "$OFFICIAL_TC"
run_plain "unprep: pl->pl"   "$ROOT/ws_pl"  "$PL_TC"

# 2b. All four combinations after full `paperlean prepare` (proving native Helper inclusion & use for pl reader,
#     and verifying official reader still succeeds on the prepared workspace) and after `--no-native`.
run_prepared_pair "prep-full: off"     "$ROOT/ws_off" ""
run_prepared_pair "prep-full: pl"      "$ROOT/ws_pl"  ""
run_prepared_pair "prep-nonative: off" "$ROOT/ws_off" "--no-native"
run_prepared_pair "prep-nonative: pl"  "$ROOT/ws_pl"  "--no-native"

# 2c. Negative fixture: native preparation leaves Helper out (`0 modules, 1 left out` because its
#     `.c` is absent while its `.olean`/`.ir` remain intact), so interpretation still succeeds and
#     prints `[`a, `b]`. Both positive native-inclusion and native-use assertions MUST reject it.
make_ws "$ROOT/ws_neg_excl" "$OFFICIAL_TC"
rm -f "$ROOT/ws_neg_excl/.lake/packages/helper_pkg/.lake/build/ir/Helper.c"
NEG_PREP_LOG="$ROOT/ws_neg_excl/prep_neg.log"
NEG_STATS="$ROOT/ws_neg_excl/native_stats_neg.tsv"
NEG_TIMING="$ROOT/ws_neg_excl/timing_neg.err"
rm -f "$NEG_STATS" "$NEG_TIMING"
prepare_ws "neg-excl" "$ROOT/ws_neg_excl" "" "$NEG_PREP_LOG"
grep -q "left out" "$NEG_PREP_LOG" ||
  fail "[neg-excl] expected 'left out' in prepare log, got: $(cat "$NEG_PREP_LOG")"
neg_out="$(
  cd "$ROOT/ws_neg_excl" &&
  env -u LD_LIBRARY_PATH -u DYLD_LIBRARY_PATH -u LEAN_SYSROOT -u LEAN_PATH -u ELAN_TOOLCHAIN \
      -u PAPERLEAN_DATA -u PAPERLEAN_DATA_ID -u LEAN_OLEAN_PACK -u LEAN_IMPORT_IMAGE -u PAPERLEAN_NATIVE_LIBS \
      -u PAPERLEAN_LEAN_SERVER -u PAPERLEAN_LEAN_SERVER_RUSAGE \
      HOME="$HOME_DIR" PATH="$PL_TC/bin:/usr/bin:/bin" \
      PAPERLEAN_CACHE_DIR="$CACHE_DIR" PAPERLEAN_IMPORT_TIMING=1 \
      PAPERLEAN_ROOT_PACKAGE=main_pkg PAPERLEAN_NATIVE_STATS="$NEG_STATS" \
      "$PL_TC/bin/paperlean" env --strict -- "$PL_TC/bin/lean" Main.lean 2>"$NEG_TIMING"
)" || fail "[neg-excl] expected interpreted fallback to succeed, got: $neg_out $(cat "$NEG_TIMING")"
check_output "neg-excl-interp" "$neg_out"
if check_helper_native_prepared "$ROOT/ws_neg_excl" "$NEG_PREP_LOG"; then
  fail "[neg-excl] check_helper_native_prepared unexpectedly accepted left-out Helper"
fi
if check_helper_native_used_direct "$NEG_TIMING" "$NEG_STATS"; then
  fail "[neg-excl] check_helper_native_used_direct unexpectedly accepted interpreted fallback (timing: $(grep 'paperlean-timing native' "$NEG_TIMING" || echo '<none>'), stats: $(cat "$NEG_STATS" 2>/dev/null))"
fi
grep -qE $'^native\tHelper\t' "$NEG_STATS" ||
  fail "[neg-excl] expected native_stats to record Helper fallback, got: $(cat "$NEG_STATS" 2>/dev/null || echo '<empty>')"

# 2d. Served (N4 fork server) path on Linux: both unprepared and with full prepared data
#     (verifying native Helper inclusion & zero native fallback on the served full-prepare path,
#      plus a negative served fixture proving left-out Helper IS caught by check_helper_native_used_served).
if [ "$(uname -s)" = "Linux" ]; then
  SOCK_DIR="$(mktemp -d "${LEAN_TEST_SOCKET_DIR:-/tmp}/pl-ospec.XXXXXX")"
  run_served() {
    local label="$1" ws="$2" use_prep="$3" expect_native="${4:-1}" sock log ru stats out n
    sock="$SOCK_DIR/srv_${label//[^a-zA-Z0-9]/_}"
    log="$ROOT/srv_${label//[^a-zA-Z0-9]/_}.log"
    ru="$ROOT/srv_${label//[^a-zA-Z0-9]/_}.ru"
    stats="$ROOT/srv_${label//[^a-zA-Z0-9]/_}.native_stats"
    rm -f "$stats"
    if [ "$use_prep" = "1" ]; then
      prepare_ws "$label" "$ws" "" "$log.prep"
      if [ "$expect_native" = "1" ]; then
        check_helper_native_prepared "$ws" "$log.prep" ||
          fail "[$label] Helper was not included in helper_pkg native library: $(cat "$log.prep")"
      fi
      (
        cd "$ws"
        setsid -f env -u LD_LIBRARY_PATH -u DYLD_LIBRARY_PATH -u LEAN_SYSROOT -u LEAN_PATH -u ELAN_TOOLCHAIN \
            -u PAPERLEAN_DATA -u PAPERLEAN_DATA_ID -u LEAN_OLEAN_PACK -u LEAN_IMPORT_IMAGE -u PAPERLEAN_NATIVE_LIBS \
            -u PAPERLEAN_IMPORT_TIMING \
            SHLVL=1 HOME="$HOME_DIR" PATH="$PL_TC/bin:/usr/bin:/bin" \
            PAPERLEAN_CACHE_DIR="$CACHE_DIR" PAPERLEAN_SERVE_LOG=1 \
            PAPERLEAN_ROOT_PACKAGE=main_pkg PAPERLEAN_NATIVE_STATS="$stats" \
            "$PL_TC/bin/paperlean" env --strict -- "$PL_TC/bin/lean" --paperlean-serve "$sock" \
            > "$log.out" 2> "$log"
      )
    else
      (
        cd "$ws"
        setsid -f env -u LD_LIBRARY_PATH -u DYLD_LIBRARY_PATH -u LEAN_SYSROOT -u LEAN_PATH -u ELAN_TOOLCHAIN \
            -u PAPERLEAN_DATA -u PAPERLEAN_DATA_ID -u LEAN_OLEAN_PACK -u LEAN_IMPORT_IMAGE -u PAPERLEAN_NATIVE_LIBS \
            -u PAPERLEAN_IMPORT_TIMING -u PAPERLEAN_NATIVE_STATS -u PAPERLEAN_ROOT_PACKAGE \
            SHLVL=1 HOME="$HOME_DIR" PATH="$PL_TC/bin:/usr/bin:/bin" \
            LEAN_PATH="$ws/.lake/packages/helper_pkg/.lake/build/lib/lean:$PL_TC/lib/lean" \
            PAPERLEAN_SERVE_LOG=1 \
            "$PL_TC/bin/lean" --paperlean-serve "$sock" > "$log.out" 2> "$log"
      )
    fi
    for n in $(seq 1 100); do [ -S "$sock" ] && break; sleep 0.1; done
    [ -S "$sock" ] || fail "[$label] server did not publish $sock: $(cat "$log" 2>&1)"
    if [ "$use_prep" = "1" ]; then
      out="$(
        cd "$ws" &&
        env -u LD_LIBRARY_PATH -u DYLD_LIBRARY_PATH -u LEAN_SYSROOT -u LEAN_PATH -u ELAN_TOOLCHAIN \
            -u PAPERLEAN_DATA -u PAPERLEAN_DATA_ID -u LEAN_OLEAN_PACK -u LEAN_IMPORT_IMAGE -u PAPERLEAN_NATIVE_LIBS \
            -u PAPERLEAN_IMPORT_TIMING \
            SHLVL=1 HOME="$HOME_DIR" PATH="$PL_TC/bin:/usr/bin:/bin" \
            PAPERLEAN_CACHE_DIR="$CACHE_DIR" \
            PAPERLEAN_ROOT_PACKAGE=main_pkg PAPERLEAN_NATIVE_STATS="$stats" \
            PAPERLEAN_LEAN_SERVER="$sock" PAPERLEAN_LEAN_SERVER_RUSAGE="$ru" \
            "$PL_TC/bin/paperlean" env --strict -- "$PL_TC/bin/lean" Main.lean 2>&1
      )" || fail "[$label] served prepared lean failed: $out"
    else
      out="$(
        cd "$ws" &&
        env -u LD_LIBRARY_PATH -u DYLD_LIBRARY_PATH -u LEAN_SYSROOT -u LEAN_PATH -u ELAN_TOOLCHAIN \
            -u PAPERLEAN_DATA -u PAPERLEAN_DATA_ID -u LEAN_OLEAN_PACK -u LEAN_IMPORT_IMAGE -u PAPERLEAN_NATIVE_LIBS \
            -u PAPERLEAN_IMPORT_TIMING -u PAPERLEAN_NATIVE_STATS -u PAPERLEAN_ROOT_PACKAGE \
            SHLVL=1 HOME="$HOME_DIR" PATH="$PL_TC/bin:/usr/bin:/bin" \
            LEAN_PATH="$ws/.lake/packages/helper_pkg/.lake/build/lib/lean:$PL_TC/lib/lean" \
            PAPERLEAN_LEAN_SERVER="$sock" PAPERLEAN_LEAN_SERVER_RUSAGE="$ru" \
            "$PL_TC/bin/lean" Main.lean 2>&1
      )" || fail "[$label] served unprepared lean failed: $out"
    fi
    grep -q '"served":true' "$ru" || fail "[$label] compile was not served: $(cat "$ru" 2>&1)"
    check_output "$label" "$out"
    if [ "$use_prep" = "1" ]; then
      if [ "$expect_native" = "1" ]; then
        check_helper_native_used_served "$stats" ||
          fail "[$label] served compile fell back to interpreter for Helper (stats: $(cat "$stats" 2>/dev/null || echo '<empty>'))"
      else
        if check_helper_native_used_served "$stats"; then
          fail "[$label] negative served fixture did NOT record Helper fallback in PAPERLEAN_NATIVE_STATS!"
        fi
      fi
    fi
    # Stop this server cleanly.
    for d in /proc/[0-9]*; do
      c="$(tr '\0' ' ' 2>/dev/null < "$d/cmdline")" || continue
      case "$c" in *"--paperlean-serve $sock"*) kill -TERM "${d#/proc/}" 2>/dev/null || true ;; esac
    done
  }
  run_served "served-unprep: off->pl" "$ROOT/ws_off" 0 0
  run_served "served-unprep: pl->pl"  "$ROOT/ws_pl"  0 0
  run_served "served-prep: off->pl"   "$ROOT/ws_off" 1 1
  run_served "served-prep: pl->pl"    "$ROOT/ws_pl"  1 1
  run_served "served-neg-excl"        "$ROOT/ws_neg_excl" 1 0
fi

# 2e. Official-built differential regression for public `SineQuaNon.sineQuaNon`:
#     duplicate theorem scores (sqaDupThm triggered by both sqaSymA and sqaSymB with different
#     tolerances) + nondefault `frequencyWeight := 0.0`. Official-built `.olean` must produce
#     byte-identical output under both official Lean v4.36.0 and PaperLean.
SQA_DIR="$ROOT/ws_sqa_diff"
rm -rf "$SQA_DIR" && mkdir -p "$SQA_DIR/lib"
cat > "$SQA_DIR/SqaFixtures.lean" <<'EOF'
def sqaSymA : Prop := True
def sqaSymB : Prop := True
theorem sqaDupThm : sqaSymA → sqaSymB → sqaSymA := fun h _ => h
theorem sqaOtherThm : sqaSymB → sqaSymB := fun h => h
EOF
cat > "$SQA_DIR/SqaCaller.lean" <<'EOF'
import Lean
import SqaFixtures
open Lean Meta LibrarySuggestions LibrarySuggestions.SineQuaNon

def runPublicSqa : MetaM (List (Name × String)) := do
  let res ← sineQuaNon (NameSet.ofList [``sqaSymA, ``sqaSymB]) 4 1.5 0.0
  return res.toList.map fun s => (s.name, s!"{s.score}")
EOF
cat > "$SQA_DIR/SqaMain.lean" <<'EOF'
import SqaCaller
#eval show Lean.Meta.MetaM Unit from do
  IO.println (repr (← runPublicSqa))
EOF
(
  cd "$SQA_DIR"
  env -u LD_LIBRARY_PATH -u DYLD_LIBRARY_PATH -u LEAN_SYSROOT -u LEAN_PATH -u ELAN_TOOLCHAIN \
      -u PAPERLEAN_DATA -u PAPERLEAN_DATA_ID -u LEAN_OLEAN_PACK -u LEAN_IMPORT_IMAGE -u PAPERLEAN_NATIVE_LIBS \
      -u PAPERLEAN_LEAN_SERVER -u PAPERLEAN_LEAN_SERVER_RUSAGE -u PAPERLEAN_NATIVE_STATS \
      HOME="$HOME_DIR" PATH="$OFFICIAL_TC/bin:/usr/bin:/bin" \
      LEAN_PATH="$SQA_DIR/lib:$OFFICIAL_TC/lib/lean" \
      "$OFFICIAL_TC/bin/lean" -o "$SQA_DIR/lib/SqaFixtures.olean" SqaFixtures.lean
  env -u LD_LIBRARY_PATH -u DYLD_LIBRARY_PATH -u LEAN_SYSROOT -u LEAN_PATH -u ELAN_TOOLCHAIN \
      -u PAPERLEAN_DATA -u PAPERLEAN_DATA_ID -u LEAN_OLEAN_PACK -u LEAN_IMPORT_IMAGE -u PAPERLEAN_NATIVE_LIBS \
      -u PAPERLEAN_LEAN_SERVER -u PAPERLEAN_LEAN_SERVER_RUSAGE -u PAPERLEAN_NATIVE_STATS \
      HOME="$HOME_DIR" PATH="$OFFICIAL_TC/bin:/usr/bin:/bin" \
      LEAN_PATH="$SQA_DIR/lib:$OFFICIAL_TC/lib/lean" \
      "$OFFICIAL_TC/bin/lean" -o "$SQA_DIR/lib/SqaCaller.olean" SqaCaller.lean
) > "$SQA_DIR/build.log" 2>&1 || fail "[sqa-diff] official build failed: $(cat "$SQA_DIR/build.log")"

sqa_off="$(
  cd "$SQA_DIR" &&
  env -u LD_LIBRARY_PATH -u DYLD_LIBRARY_PATH -u LEAN_SYSROOT -u LEAN_PATH -u ELAN_TOOLCHAIN \
      -u PAPERLEAN_DATA -u PAPERLEAN_DATA_ID -u LEAN_OLEAN_PACK -u LEAN_IMPORT_IMAGE -u PAPERLEAN_NATIVE_LIBS \
      -u PAPERLEAN_LEAN_SERVER -u PAPERLEAN_LEAN_SERVER_RUSAGE -u PAPERLEAN_NATIVE_STATS \
      HOME="$HOME_DIR" PATH="$OFFICIAL_TC/bin:/usr/bin:/bin" \
      LEAN_PATH="$SQA_DIR/lib:$OFFICIAL_TC/lib/lean" \
      "$OFFICIAL_TC/bin/lean" SqaMain.lean 2>&1
)" || fail "[sqa-diff] official run failed: $sqa_off"

sqa_pl="$(
  cd "$SQA_DIR" &&
  env -u LD_LIBRARY_PATH -u DYLD_LIBRARY_PATH -u LEAN_SYSROOT -u LEAN_PATH -u ELAN_TOOLCHAIN \
      -u PAPERLEAN_DATA -u PAPERLEAN_DATA_ID -u LEAN_OLEAN_PACK -u LEAN_IMPORT_IMAGE -u PAPERLEAN_NATIVE_LIBS \
      -u PAPERLEAN_LEAN_SERVER -u PAPERLEAN_LEAN_SERVER_RUSAGE -u PAPERLEAN_NATIVE_STATS \
      HOME="$HOME_DIR" PATH="$PL_TC/bin:/usr/bin:/bin" \
      LEAN_PATH="$SQA_DIR/lib:$PL_TC/lib/lean" \
      "$PL_TC/bin/lean" SqaMain.lean 2>&1
)" || fail "[sqa-diff] PaperLean run failed: $sqa_pl"

[ "$sqa_off" = "$sqa_pl" ] ||
  fail "[sqa-diff] public sineQuaNon diverged! official='$sqa_off' paperlean='$sqa_pl'"
# Confirm the fixture actually exercised duplicate scores (sqaDupThm appears twice) and default
# initial-trigger frequency weighting (first score != 1.000000).
dup_cnt="$(printf '%s\n' "$sqa_off" | grep -o 'sqaDupThm' | wc -l | tr -d ' ')"
[ "$dup_cnt" -ge 2 ] ||
  fail "[sqa-diff] fixture did not exercise duplicate theorem scores (sqaDupThm count=$dup_cnt): $sqa_off"
case "$sqa_off" in
  *'("1.000000")'*|*' "1.000000")'*) fail "[sqa-diff] fixture unexpectedly had unweighted 1.000000 score: $sqa_off" ;;
esac

# 2f. Exact IR parity for the generated closures of `Std.Http.Server.Connection.buildPollSources`.
#     Official-built native code that reuses these private closures (or their specializations) passes
#     arguments by position. rel027g/0.2.6 had the same names and IR types as official but permuted
#     the captures of `._redArg` -> `._lam_5` and the field order of `PollSources.mk` (the P16 TC
#     cross-command cache changed FVarId order while the shipped library was built). Print both
#     declarations from each toolchain's own library and require byte-identical IR.
POLL_DIR="$ROOT/ws_poll_ir"
rm -rf "$POLL_DIR" && mkdir -p "$POLL_DIR"
cat > "$POLL_DIR/PrintIR.lean" <<'EOF'
import Lean
open Lean

def privPrefix : Name := Name.mkNum `_private.Std.Http.Server.Connection 0

def names : List Name := [
  privPrefix ++ `Std.Http.Server.Connection.buildPollSources._redArg,
  privPrefix ++ `Std.Http.Server.Connection.buildPollSources._redArg._lam_0,
  privPrefix ++ `Std.Http.Server.Connection.buildPollSources._redArg._lam_5]

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Std.Http.Server.Connection }] {}
  let mut rc : UInt32 := 0
  for n in names do
    match IR.findEnvDecl env n with
    | some d => IO.println s!"=== {n}\n{d}"
    | none => IO.println s!"=== {n}\nMISSING"; rc := 1
  return rc
EOF
print_poll_ir() {
  local tc="$1"
  ( cd "$POLL_DIR" &&
    env -u LD_LIBRARY_PATH -u DYLD_LIBRARY_PATH -u LEAN_SYSROOT -u LEAN_PATH -u ELAN_TOOLCHAIN \
        -u PAPERLEAN_DATA -u PAPERLEAN_DATA_ID -u LEAN_OLEAN_PACK -u LEAN_IMPORT_IMAGE -u PAPERLEAN_NATIVE_LIBS \
        -u PAPERLEAN_LEAN_SERVER -u PAPERLEAN_LEAN_SERVER_RUSAGE -u PAPERLEAN_NATIVE_STATS \
        HOME="$HOME_DIR" PATH="$tc/bin:/usr/bin:/bin" \
        "$tc/bin/lean" --run PrintIR.lean 2>&1 )
}
poll_off="$(print_poll_ir "$OFFICIAL_TC")" || fail "[poll-ir] official IR print failed: $poll_off"
poll_pl="$(print_poll_ir "$PL_TC")" || fail "[poll-ir] PaperLean IR print failed: $poll_pl"
[ "$(printf '%s\n' "$poll_off" | grep -c '^def _private\.Std\.Http\.Server\.Connection\.0\.')" = 3 ] ||
  fail "[poll-ir] official IR print did not show the 3 declarations: $poll_off"
[ "$poll_off" = "$poll_pl" ] ||
  fail "[poll-ir] buildPollSources IR differs from official (capture/field order): $(diff <(printf '%s\n' "$poll_off") <(printf '%s\n' "$poll_pl") | head -20)"

check_ir_specs
echo "OFFICIAL-SPEC-COMPAT-OK"
