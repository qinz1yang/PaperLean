# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Tests the life of the fork server of `lean` (`lean --paperlean-serve <socket>`, `src/util/paperlean_server.cpp`): its
# socket has mode 0600 whatever the umask, appears only when the server listens, and nothing else is left in the
# directory; a path that is no socket, one that a server listens on, and a directory that does not exist are refused,
# and what exists is not touched; a stale socket is replaced; the server ends, with 0 and without its socket, on
# SIGTERM, when it has been idle for `PAPERLEAN_SERVE_IDLE_S` seconds (a served compile counts as activity), and when
# its socket is removed or replaced (it then leaves the new socket alone).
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
# `&`: a background command of a script has SIGINT and SIGQUIT ignored, and no client has.) Sets SERVER_PID.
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
# wait_gone <pid> <seconds>: the process ends in that time
wait_gone() {
  local n
  for n in $(seq 1 $(($2 * 10))); do kill -0 "$1" 2> /dev/null || return 0; sleep 0.1; done
  fail "process $1 did not end within $2 seconds"
}

WS="$(cd "$TMP_DIR" && pwd -P)/ws"
mkdir -p "$WS"
cd "$WS"
export LEAN_PATH="$WS"
printf 'def a : Nat := 1\n#eval a\n' > A.lean
SOCK="$SOCK_DIR/a"
LOG="$TMP_DIR/server.log"
served() { # <rusage file>: a compile through the server of $SOCK, which must be served
  run env SHLVL=1 PAPERLEAN_LEAN_SERVER="$SOCK" PAPERLEAN_LEAN_SERVER_RUSAGE="$1" lean A.lean -o "$1.olean"
  grep -q '"served":true' "$1" || fail "the compile was not served: $(cat "$1" 2>&1); the server said: $(cat "$LOG" 2>&1)"
}

# The socket: mode 0600 whatever the umask, and nothing but the socket in its directory.
( umask 0; server_start "$SOCK_DIR/u" "$TMP_DIR/umask.log" )
[ "$(stat -c %a "$SOCK_DIR/u")" = 600 ] || fail "the socket has mode $(stat -c %a "$SOCK_DIR/u") under umask 0, not 600"
kill -TERM "$(server_pids "$SOCK_DIR/u" | head -1)"
for n in $(seq 1 100); do [ -e "$SOCK_DIR/u" ] || break; sleep 0.1; done
server_start "$SOCK" "$LOG" PAPERLEAN_SERVE_LOG=1
[ "$(stat -c %a "$SOCK")" = 600 ] || fail "the socket has mode $(stat -c %a "$SOCK"), not 600"
[ "$(ls "$SOCK_DIR")" = a ] || fail "the directory of the socket holds other files: $(ls -a "$SOCK_DIR")"
served "$TMP_DIR/ru1"

# What is refused, and left alone: a second server for the same socket, a path that is no socket, a directory that does
# not exist, and extra arguments (`lean` itself rejects the option then).
capture_exit 1 lean --paperlean-serve "$SOCK"
check_out_contains "already listening"
[ "$(server_pids "$SOCK")" = "$SERVER_PID" ] && [ -S "$SOCK" ] || fail "the second server disturbed the first"
served "$TMP_DIR/ru2"
echo keep > "$SOCK_DIR/file"
capture_exit 1 lean --paperlean-serve "$SOCK_DIR/file"
check_out_contains "not a socket"
[ "$(cat "$SOCK_DIR/file")" = keep ] || fail "the path that is no socket was changed"
mkdir "$SOCK_DIR/dir"
capture_exit 1 lean --paperlean-serve "$SOCK_DIR/dir"
[ -d "$SOCK_DIR/dir" ] || fail "the directory was removed"
capture_exit 1 lean --paperlean-serve "$SOCK_DIR/missing/dir/s"
capture_fail lean --paperlean-serve "$SOCK_DIR/b" extra
[ ! -e "$SOCK_DIR/b" ] || fail "extra arguments made a server"

# A socket is published only when the server listens: a client that connects as soon as the name exists is accepted.
python3 -I - "$(command -v lean)" "$SOCK_DIR/p" "$WS" << 'PY' || fail "a connection to a socket that had just appeared was refused"
import os, socket, subprocess, sys, time
lean, path, ws = sys.argv[1:4]
p = subprocess.Popen([lean, "--paperlean-serve", path], cwd=ws, start_new_session=True,
                     stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
try:
    end = time.time() + 30
    while not os.path.exists(path):
        if time.time() > end or p.poll() is not None:
            sys.exit("the server did not publish its socket")
    s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    s.connect(path)
    s.close()
finally:
    p.terminate()
    p.wait(timeout=30)
PY

# A stale socket (a server that was killed) is replaced.
kill -KILL "$SERVER_PID"
wait_gone "$SERVER_PID" 10
[ -S "$SOCK" ] || fail "a killed server removed its socket (the test needs a stale one)"
server_start "$SOCK" "$LOG" PAPERLEAN_SERVE_LOG=1
served "$TMP_DIR/ru3"

# The socket is removed or replaced: the server ends, and leaves a socket that is not its own.
rm -f "$SOCK"
wait_gone "$SERVER_PID" 10
grep -q "removed or replaced" "$LOG" || fail "the server did not say why it ended: $(cat "$LOG")"
server_start "$SOCK" "$LOG" PAPERLEAN_SERVE_LOG=1
OLD="$SERVER_PID"
rm -f "$SOCK"
server_start "$SOCK" "$TMP_DIR/server-new.log" PAPERLEAN_SERVE_LOG=1
NEW="$SERVER_PID"
wait_gone "$OLD" 10
[ "$(server_pids "$SOCK")" = "$NEW" ] && [ -S "$SOCK" ] || fail "the server that was replaced removed the socket of the new one"
served "$TMP_DIR/ru4"

# SIGTERM: the server ends and takes its socket with it.
kill -TERM "$NEW"
wait_gone "$NEW" 10
[ ! -e "$SOCK" ] || fail "the server left its socket after SIGTERM"
grep -q "stopping" "$TMP_DIR/server-new.log" || fail "the server did not log its stop"

# The exit codes (the servers are children of this shell here, nothing is served by them): 0 on SIGTERM and after the
# idle time.
lean --paperlean-serve "$SOCK" > /dev/null 2>&1 &
pid=$!
for n in $(seq 1 100); do [ -S "$SOCK" ] && break; sleep 0.1; done
[ -S "$SOCK" ] || fail "the server did not publish its socket"
kill -TERM "$pid"
rc=0; wait "$pid" || rc=$?
[ "$rc" = 0 ] || fail "the server that got SIGTERM ended with $rc"
[ ! -e "$SOCK" ] || fail "the server left its socket after SIGTERM"
PAPERLEAN_SERVE_IDLE_S=2 lean --paperlean-serve "$SOCK" > /dev/null 2>&1 &
pid=$!
for n in $(seq 1 100); do [ -S "$SOCK" ] && break; sleep 0.1; done
[ -S "$SOCK" ] || fail "the server did not publish its socket"
rc=0; wait "$pid" || rc=$?
[ "$rc" = 0 ] || fail "the idle server ended with $rc"
[ ! -e "$SOCK" ] || fail "the idle server left its socket"

# The idle time: nothing happens before it ends, activity starts it anew, and the server ends after it.
server_start "$SOCK" "$LOG" PAPERLEAN_SERVE_LOG=1 PAPERLEAN_SERVE_IDLE_S=4
sleep 2
served "$TMP_DIR/ru5"
sleep 2.5
kill -0 "$SERVER_PID" 2> /dev/null || fail "the server ended although a compile had been served less than 4 seconds ago: $(cat "$LOG")"
wait_gone "$SERVER_PID" 15
[ ! -e "$SOCK" ] || fail "the idle server left its socket"
grep -q "idle timeout" "$LOG" || fail "the server did not log the idle timeout: $(cat "$LOG")"
