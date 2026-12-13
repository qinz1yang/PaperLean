# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Tests the fork server of `lean` (`lean --paperlean-serve <socket>`, `PAPERLEAN_LEAN_SERVER=<socket>`,
# `src/util/paperlean_server.cpp`): a compile that it serves gives the same `.olean`, `.ilean` and `.c`, the same
# standard output and error and the same exit code as a fresh `lean`, for modules that compile, one with an error and
# one that exits with 7; a compile with `-D` is served; the commands that it does not serve (`--stdin`) run in the
# client without reaching it;
# sixteen clients at once are all served; the client writes the resource usage of the child it waited for.
case "$(uname -s)" in Linux) ;; *) return 0 ;; esac

# Sockets live in a directory with a short path (a socket path has at most 107 bytes).
SOCK_DIR="$(cd "$TMP_DIR" && pwd -P)/s"
[ ${#SOCK_DIR} -le 70 ] || SOCK_DIR="$(mktemp -d "${LEAN_TEST_SOCKET_DIR:-/tmp}/lean-srv.XXXXXX")"
mkdir -p "$SOCK_DIR"

# the pids of the servers that were started for socket $1
server_pids() {
  local d c
  for d in /proc/[0-9]*; do
    c="$(tr '\0' ' ' 2> /dev/null < "$d/cmdline")" || continue
    case "$c" in *"--paperlean-serve $1 "*) echo "${d#/proc/}" ;; esac
  done
  return 0
}
kill_servers() {
  local d c
  for d in /proc/[0-9]*; do
    c="$(tr '\0' ' ' 2> /dev/null < "$d/cmdline")" || continue
    case "$c" in *"--paperlean-serve $SOCK_DIR/"*) kill -KILL "${d#/proc/}" 2> /dev/null || true ;; esac
  done
}
trap 'kill_servers; rm -rf "$TMP_DIR" "$SOCK_DIR"' EXIT
# (bash lowers SHLVL for a command that it starts without a fork, such as the last command of the subshell of `run`, so
# that a server and a client could differ in the environment by it: SHLVL is set explicitly for both.)
# server_start <socket> <log> [VAR=value ...]: a server with this directory, environment and limits. (`setsid -f`, not
# `&`: a background command of a script has SIGINT and SIGQUIT ignored, and no client has.)
server_start() {
  local sock="$1" log="$2" n p known; shift 2
  known=" $(server_pids "$sock" | tr '\n' ' ') "
  setsid -f env SHLVL=1 "$@" lean --paperlean-serve "$sock" > "$log.out" 2> "$log"
  for n in $(seq 1 100); do
    if [ -S "$sock" ]; then
      for p in $(server_pids "$sock"); do
        case "$known" in *" $p "*) ;; *) SERVER_PID="$p"; echo "$p" > "$log.pid"; return 0 ;; esac
      done
    fi
    sleep 0.1
  done
  fail "the server did not publish $sock: $(cat "$log" 2>&1)"
}
server_stop() { # <socket>: SIGTERM, and the server ends
  local pid n; pid="$(server_pids "$1" | head -1)"
  [ -n "$pid" ] || return 0
  kill -TERM "$pid"
  for n in $(seq 1 100); do kill -0 "$pid" 2> /dev/null || return 0; sleep 0.1; done
  fail "the server did not end after SIGTERM"
}

WS="$(cd "$TMP_DIR" && pwd -P)/ws"
LIB="$WS/lib"
mkdir -p "$WS" "$LIB"
cd "$WS"
export LEAN_PATH="$LIB"
SOCK="$SOCK_DIR/a"
LOG="$TMP_DIR/server.log"

printf 'def a : Nat := 1\ntheorem a_eq : a = 1 := rfl\n#eval a\n' > A.lean
printf 'import A\ndef b : Nat := a + 1\n#print axioms a_eq\n#check b\n#eval b\n' > B.lean
printf 'def bad : Nat := "text"\n' > Err.lean
printf 'def ok : Nat := 1\n#eval (IO.Process.exit 7 : IO Unit)\n' > Exit7.lean
printf 'def f (n : Nat) : Nat := sorry\n' > Sorry.lean
cat > Det.lean <<'END'
def d1 (n : Nat) : Nat := n + 1
theorem t1 (n : Nat) : d1 n = n + 1 := rfl
class MyCls (α : Type) where val : Nat
instance : MyCls Nat := ⟨7⟩
instance : MyCls Bool := ⟨11⟩
def tcTest : Nat := MyCls.val (α := Nat) + MyCls.val (α := Bool)
theorem t2 : tcTest = 18 := rfl
#check tcTest
#print axioms t2
END
# (B imports A, which is read from $LIB by every compile)
run lean A.lean -o "$LIB/A.olean" -i "$LIB/A.ilean"

# run_compile <dir> <module> [VAR=value ...]: `lean <module>.lean` with the outputs in <dir>; the exit code and what the
# compile printed are kept in <dir>/<module>.rc, .out and .err.
run_compile() {
  local dir="$1" m="$2" rc=0; shift 2
  mkdir -p "$dir"
  env SHLVL=1 "$@" lean "$m.lean" -o "$dir/$m.olean" -i "$dir/$m.ilean" -c "$dir/$m.c" > "$dir/$m.out" 2> "$dir/$m.err" || rc=$?
  echo "$rc" > "$dir/$m.rc"
}
forked() { grep -c 'forked child' "$LOG" || true; }
served_ru() { # <rusage file>: the file says the compile was served, in the form that is documented
  grep -Eq '^\{"utime_s":[0-9]+\.[0-9]{6},"stime_s":[0-9]+\.[0-9]{6},"maxrss_kb":[0-9]+,"minflt":[0-9]+,"majflt":[0-9]+,"served":true\}$' "$1" ||
    fail "$1 is not the resource usage of a served child: $(cat "$1" 2>&1)"
}
not_served_ru() { [ "$(cat "$1" 2>&1)" = '{"served":false}' ] || fail "$1 does not say the compile ran in the client: $(cat "$1" 2>&1)"; }

F="$TMP_DIR/fresh"
S="$TMP_DIR/served"
RU="$TMP_DIR/ru"
mkdir -p "$RU"
server_start "$SOCK" "$LOG" PAPERLEAN_SERVE_LOG=1
[ "$(stat -c %a "$SOCK")" = 600 ] || fail "the socket has mode $(stat -c %a "$SOCK"), not 600"

# Fresh against served, for every module.
modules="A B Err Exit7 Sorry"
for m in $modules; do
  run_compile "$F" "$m"
  run_compile "$S" "$m" PAPERLEAN_LEAN_SERVER="$SOCK" PAPERLEAN_LEAN_SERVER_RUSAGE="$RU/$m.ru"
  served_ru "$RU/$m.ru"
  for f in "$F/$m".*; do
    cmp "$f" "$S/$(basename "$f")" || fail "$(basename "$f") differs between a fresh and a served compile"
  done
  [ "$(ls "$F" | grep -c "^$m\.")" = "$(ls "$S" | grep -c "^$m\.")" ] || fail "the served $m compile wrote other files than the fresh one"
done
[ "$(cat "$F/A.rc")" = 0 ] && [ "$(cat "$F/B.rc")" = 0 ] || fail "A or B did not compile"
[ "$(cat "$F/Err.rc")" != 0 ] && [ -s "$F/Err.out" ] || fail "Err.lean did not fail with a message"
[ "$(cat "$F/Exit7.rc")" = 7 ] && [ "$(cat "$S/Exit7.rc")" = 7 ] || fail "Exit7.lean did not exit with 7: fresh $(cat "$F/Exit7.rc"), served $(cat "$S/Exit7.rc")"
[ -s "$F/A.olean" ] && [ -s "$F/B.c" ] || fail "no outputs"
[ "$(forked)" = 5 ] || fail "the server forked $(forked) children for 5 served compiles: $(cat "$LOG")"

# `--json` and `--setup` are served as well.
printf '{"name":"A","isModule":false,"importArts":{},"dynlibs":[],"plugins":[],"options":{}}\n' > A.setup.json
for mode in fresh served; do
  extra=()
  [ $mode = served ] && extra=(SHLVL=1 PAPERLEAN_LEAN_SERVER="$SOCK" PAPERLEAN_LEAN_SERVER_RUSAGE="$RU/json-$mode.ru")
  rc=0
  env "${extra[@]}" lean A.lean --json --setup A.setup.json -o "$TMP_DIR/j-$mode.olean" > "$TMP_DIR/j-$mode.out" 2> "$TMP_DIR/j-$mode.err" || rc=$?
  echo "$rc" > "$TMP_DIR/j-$mode.rc"
done
for e in out err rc olean; do cmp "$TMP_DIR/j-fresh.$e" "$TMP_DIR/j-served.$e" || fail "--json --setup: $e differs"; done
served_ru "$RU/json-served.ru"

# What is not an ordinary compile runs in the client and never reaches the server: `--stdin`, `--run` and the like
# give what a fresh `lean` gives, and the server forks nothing for them; compiles with `-R`, `-D`, and per-module
# heartbeat recording (`PAPERLEAN_HEARTBEATS_FILE`/`PAPERLEAN_HEARTBEATS_KEY`) are served with identical outputs and
# heartbeat counts (never higher than fresh).
before="$(forked)"
for mode in fresh served; do
  extra=()
  [ $mode = served ] && extra=(SHLVL=1 PAPERLEAN_LEAN_SERVER="$SOCK" PAPERLEAN_LEAN_SERVER_RUSAGE="$RU/stdin-$mode.ru")
  rc=0
  env "${extra[@]}" lean --stdin < A.lean > "$TMP_DIR/stdin-$mode.out" 2> "$TMP_DIR/stdin-$mode.err" || rc=$?
  echo "$rc" > "$TMP_DIR/stdin-$mode.rc"
  extra=()
  [ $mode = served ] && extra=(SHLVL=1 PAPERLEAN_LEAN_SERVER="$SOCK" PAPERLEAN_LEAN_SERVER_RUSAGE="$RU/D-$mode.ru")
  rc=0
  env "${extra[@]}" lean -R "$WS" -DmaxRecDepth=300 -D maxHeartbeats=200000 A.lean -o "$TMP_DIR/D-$mode.olean" > "$TMP_DIR/D-$mode.out" 2> "$TMP_DIR/D-$mode.err" || rc=$?
  echo "$rc" > "$TMP_DIR/D-$mode.rc"
  # Low heartbeat limit timeout must match fresh identically (both fail identically).
  extra=()
  [ $mode = served ] && extra=(SHLVL=1 PAPERLEAN_LEAN_SERVER="$SOCK" PAPERLEAN_LEAN_SERVER_RUSAGE="$RU/hb-lim-$mode.ru")
  rc=0
  env "${extra[@]}" lean -R "$WS" -DmaxHeartbeats=1 B.lean -o "$TMP_DIR/hb-lim-$mode.olean" > "$TMP_DIR/hb-lim-$mode.out" 2> "$TMP_DIR/hb-lim-$mode.err" || rc=$?
  echo "$rc" > "$TMP_DIR/hb-lim-$mode.rc"
  # Per-module heartbeat recording (env vars read post-fork): served child writes its own file with exact `(used, max)` equality.
  extra=(PAPERLEAN_HEARTBEATS_FILE="$TMP_DIR/hb-$mode.jsonl" PAPERLEAN_HEARTBEATS_KEY="key-$mode")
  [ $mode = served ] && extra+=(SHLVL=1 PAPERLEAN_LEAN_SERVER="$SOCK" PAPERLEAN_LEAN_SERVER_RUSAGE="$RU/hb-rec-$mode.ru")
  rc=0
  env "${extra[@]}" lean -R "$WS" -DElab.async=false Det.lean -o "$TMP_DIR/hb-rec-$mode.olean" > "$TMP_DIR/hb-rec-$mode.out" 2> "$TMP_DIR/hb-rec-$mode.err" || rc=$?
  echo "$rc" > "$TMP_DIR/hb-rec-$mode.rc"
done
for t in stdin D hb-lim hb-rec; do
  for e in out err rc; do cmp "$TMP_DIR/$t-fresh.$e" "$TMP_DIR/$t-served.$e" || fail "$t: $e differs"; done
done
not_served_ru "$RU/stdin-served.ru"
# (options `-R`, `-D` and per-module heartbeat vars are read after the fork point: served with identical results)
served_ru "$RU/D-served.ru"
served_ru "$RU/hb-lim-served.ru"
served_ru "$RU/hb-rec-served.ru"
[ "$(cat "$TMP_DIR/hb-lim-fresh.rc")" != 0 ] || fail "-DmaxHeartbeats=1 unexpectedly succeeded"
cmp "$TMP_DIR/D-fresh.olean" "$TMP_DIR/D-served.olean" || fail "-R/-D: the olean differs"
cmp "$TMP_DIR/hb-rec-fresh.olean" "$TMP_DIR/hb-rec-served.olean" || fail "hb-rec: the olean differs"
python3 -I - "$TMP_DIR/hb-fresh.jsonl" "$TMP_DIR/hb-served.jsonl" <<'PY'
import copy, json, sys
f = json.load(open(sys.argv[1]))
s = json.load(open(sys.argv[2]))
assert f.get("traceHash") == "key-fresh" and s.get("traceHash") == "key-served", (f, s)
assert f.get("module") == s.get("module") and f.get("format") == s.get("format"), (f, s)
EXPECTED_NAMES = {"d1", "t1", "MyCls", "tcTest", "t2"}

def by_decl(rec):
    decls = rec.get("decls")
    assert isinstance(decls, list) and len(decls) > 0, f"empty decls: {rec}"
    out = {}
    for d in decls:
        k = (d["name"], d["line"], d["col"], d["endLine"], d["endCol"])
        out.setdefault(k, []).append((d["used"], d["max"]))
    for k in out:
        out[k].sort()
    return out

def check_exact(fresh_rec, served_rec):
    fd, sd = by_decl(fresh_rec), by_decl(served_rec)
    names = {k[0] for k in fd}
    missing = EXPECTED_NAMES - names
    assert not missing, f"missing expected decls: {missing} (got {names})"
    assert set(fd.keys()) == set(sd.keys()), f"served heartbeat decl keys differ: {set(fd) ^ set(sd)}"
    for k in fd:
        assert len(fd[k]) == len(sd[k]), f"decl {k} count differs: {fd[k]} vs {sd[k]}"
        for (ua, ma), (ub, mb) in zip(fd[k], sd[k]):
            assert ma == mb, f"decl {k} max differs: {ma} vs {mb}"
            assert ub == ua, f"decl {k} heartbeats differ (exact equality required): fresh={ua} served={ub}"

check_exact(f, s)

# Mandatory negative control 1: increasing one served declaration's count by +1 MUST fail.
s_plus1 = copy.deepcopy(s)
s_plus1["decls"][0]["used"] += 1
try:
    check_exact(f, s_plus1)
except AssertionError as exc:
    assert "heartbeats differ" in str(exc), f"unexpected failure for +1 negative control: {exc}"
else:
    raise SystemExit("negative control (+1 served heartbeat) unexpectedly passed")

# Mandatory negative control 2: empty decls MUST fail.
s_empty = copy.deepcopy(s)
s_empty["decls"] = []
try:
    check_exact(f, s_empty)
except AssertionError:
    pass
else:
    raise SystemExit("negative control (empty decls) unexpectedly passed")
PY
[ "$(forked)" = "$((before + 3))" ] || fail "the server did not fork exactly 3 times (-R/-D, hb-lim, hb-rec)"
before="$(forked)"

# PAPERLEAN_NATIVE_STATS is served (read after the fork point).
SOCK_NS="$SOCK_DIR/ns"
LOG_NS="$TMP_DIR/server-ns.log"
server_start "$SOCK_NS" "$LOG_NS" PAPERLEAN_SERVE_LOG=1 PAPERLEAN_NATIVE_STATS="$TMP_DIR/native-stats.txt"
run_compile "$TMP_DIR/ns-served" B PAPERLEAN_NATIVE_STATS="$TMP_DIR/native-stats.txt" \
  PAPERLEAN_LEAN_SERVER="$SOCK_NS" PAPERLEAN_LEAN_SERVER_RUSAGE="$RU/ns.ru"
served_ru "$RU/ns.ru"
for f in "$F"/B.*; do cmp "$f" "$TMP_DIR/ns-served/$(basename "$f")" || fail "PAPERLEAN_NATIVE_STATS: $(basename "$f") differs"; done
server_stop "$SOCK_NS"

# Without `PAPERLEAN_LEAN_SERVER` nothing reaches the server and nothing is written.
rm -f "$RU/none.ru"
run env PAPERLEAN_LEAN_SERVER_RUSAGE="$RU/none.ru" lean A.lean -o "$TMP_DIR/none.olean"
[ ! -e "$RU/none.ru" ] || fail "a compile without PAPERLEAN_LEAN_SERVER wrote a resource usage file"
cmp "$F/A.olean" "$TMP_DIR/none.olean" || fail "a plain compile gives another olean"
[ "$(forked)" = "$before" ] || fail "a plain compile reached the server"

# Sixteen clients at once. (`xargs` starts them, not `&`: a background command of a script has SIGINT and SIGQUIT
# ignored, which the server does not, and then it would refuse them.)
P="$TMP_DIR/par"
mkdir -p "$P"
seq 1 16 | xargs -P 16 -I{} sh -c '
  exec env SHLVL=1 PAPERLEAN_LEAN_SERVER="$1" PAPERLEAN_LEAN_SERVER_RUSAGE="$2/p$0.ru" \
    lean B.lean -o "$2/p$0.olean" -i "$2/p$0.ilean" -c "$2/p$0.c" > "$2/p$0.out" 2> "$2/p$0.err"' {} "$SOCK" "$P"
for n in $(seq 1 16); do
  served_ru "$P/p$n.ru"
  for e in olean ilean c; do cmp "$P/p$n.$e" "$F/B.$e" || fail "client $n: the $e differs from the fresh one"; done
  for e in out err; do cmp "$P/p$n.$e" "$F/B.$e" || fail "client $n: the standard $e differs from the fresh one"; done
done
[ "$(forked)" = "$((before + 16))" ] || fail "the server forked $(( $(forked) - before )) children for 16 clients"
[ "$(grep -c 'refused' "$LOG" || true)" = 0 ] || fail "the server refused a request: $(grep refused "$LOG")"

# The server ends on SIGTERM and removes its socket.
server_stop "$SOCK"
[ ! -e "$SOCK" ] || fail "the server left its socket"
