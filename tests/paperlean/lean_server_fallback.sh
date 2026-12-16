# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Tests that a compile gives the same files, output and exit code whether the fork server of `lean`
# (`src/util/paperlean_server.cpp`) serves it or not: with no server, a server of another protocol, one that closes
# the connection or never answers, a server that refuses because the environment, a resource limit, the working
# directory or the executable of the client differs from its own, thirty refusals in a row under `RLIMIT_NOFILE=64`
# (a refusal must not keep the descriptors of the request) and a served compile after them, and a server that is
# killed before it accepts and one that is killed after it has accepted and before it forks.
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

WS="$(cd "$TMP_DIR" && pwd -P)/ws"
LIB="$WS/lib"
mkdir -p "$WS" "$LIB"
cd "$WS"
START_OLDPWD="$OLDPWD" # (`cd` changes OLDPWD, which is part of the environment)
export LEAN_PATH="$LIB"
SOCK="$SOCK_DIR/a"
LOG="$TMP_DIR/server.log"
CLIENT_LEAN=lean
printf 'def p : Nat := 1\ntheorem p_eq : p = 1 := rfl\n#eval p\n' > "$WS/P.lean"

# run_compile <dir> [VAR=value ...]: compiles $WS/P.lean into <dir> with $CLIENT_LEAN; the exit code and what the
# compile printed are kept in <dir>/P.rc, .out and .err
run_compile() {
  local dir="$1" rc=0; shift
  mkdir -p "$dir"
  env SHLVL=1 "$@" "$CLIENT_LEAN" "$WS/P.lean" -o "$dir/P.olean" -i "$dir/P.ilean" -c "$dir/P.c" > "$dir/P.out" 2> "$dir/P.err" || rc=$?
  echo "$rc" > "$dir/P.rc"
}
served_ru() { # <rusage file> [server log]: the file says the compile was served
  local srv_log="${2:-$LOG}"
  grep -Eq '^\{"utime_s":[0-9]+\.[0-9]{6},"stime_s":[0-9]+\.[0-9]{6},"maxrss_kb":[0-9]+,"minflt":[0-9]+,"majflt":[0-9]+,"served":true\}$' "$1" ||
    fail "$1 is not the resource usage of a served child: $(cat "$1" 2>&1) (server log $srv_log: $(cat "$srv_log" 2>&1))"
}
not_served_ru() {
  local srv_log="${2:-$LOG}"
  [ "$(cat "$1" 2>&1)" = '{"served":false}' ] ||
    fail "$1 does not say the compile ran in the client: $(cat "$1" 2>&1) (server log $srv_log: $(cat "$srv_log" 2>&1))"
}
F="$TMP_DIR/fresh"
run_compile "$F"
[ "$(cat "$F/P.rc")" = 0 ] && [ -s "$F/P.olean" ] || fail "P.lean did not compile: $(cat "$F/P.out" "$F/P.err")"
same_as_fresh() { # <dir> <label>
  for f in "$F"/P.*; do cmp "$f" "$1/$(basename "$f")" || fail "$2: $(basename "$f") differs from the fresh compile"; done
}
# attempt <name> <served|fresh> [VAR=value ...]: a compile through the server of $SOCK that must give what the fresh
# one gave, and be served, or run in the client, as said. (Avoid `local name`: Nix shells export `name`, so a bash
# local of that name inherits export and mutates the client's environment.)
attempt() {
  local case_name="$1" expect="$2"; shift 2
  run_compile "$TMP_DIR/at-$case_name" PAPERLEAN_LEAN_SERVER="$SOCK" PAPERLEAN_LEAN_SERVER_RUSAGE="$TMP_DIR/at-$case_name.ru" "$@"
  same_as_fresh "$TMP_DIR/at-$case_name" "$case_name"
  if [ "$expect" = served ]; then served_ru "$TMP_DIR/at-$case_name.ru"; else not_served_ru "$TMP_DIR/at-$case_name.ru"; fi
}
refused() { grep -q "refused request: $1" "$LOG" || fail "the server did not refuse because $1: $(cat "$LOG")"; }

# No server: nothing listens, or the path is no socket.
attempt none fresh
SOCK="$TMP_DIR/not-a-socket"
echo x > "$SOCK"
attempt file fresh
SOCK="$SOCK_DIR/a"

# A server that is not ours: a frame of another protocol, garbage, a closed connection, no answer (the client waits
# five seconds for the server and then runs the compile).
fake_server() { # <socket> <mode>: accepts one connection, reads the request and misbehaves
  python3 -I - "$1" "$2" << 'PY' &
import os, socket, struct, sys, time
path, mode = sys.argv[1], sys.argv[2]
s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
s.bind(path)
s.listen(4)
conn, _ = s.accept()
try:
    conn.recvmsg(1 << 20, socket.CMSG_LEN(64 * 4))
    if mode == "other":
        conn.sendall(struct.pack("<III", 0x32534C50, 3, 4) + struct.pack("<I", 1234))
    elif mode == "garbage":
        conn.sendall(b"this is not a frame")
    elif mode == "stall":
        time.sleep(8)
finally:
    conn.close()
    s.close()
    os.unlink(path)
PY
  FAKE_PID=$!
  local n
  for n in $(seq 1 100); do [ -S "$1" ] && return 0; sleep 0.1; done
  fail "the fake server did not start"
}
for mode in other garbage close stall; do
  SOCK="$SOCK_DIR/fake-$mode"
  fake_server "$SOCK" "$mode"
  attempt "fake-$mode" fresh
  wait "$FAKE_PID" || fail "the fake server of mode $mode failed"
done
SOCK="$SOCK_DIR/a"

# The server of this toolchain, and requests that differ from it.
server_start "$SOCK" "$LOG" PAPERLEAN_SERVE_LOG=1
attempt same served
# A client with no standard input would send its own socket as the child's: it runs the compile itself.
mkdir -p "$TMP_DIR/at-closed"
rc=0
# (the variables are set by the shell, not by `env`: some `env` programs open /dev/null for a closed standard input)
SHLVL=1 PAPERLEAN_LEAN_SERVER="$SOCK" PAPERLEAN_LEAN_SERVER_RUSAGE="$TMP_DIR/at-closed.ru" \
  lean "$WS/P.lean" -o "$TMP_DIR/at-closed/P.olean" -i "$TMP_DIR/at-closed/P.ilean" -c "$TMP_DIR/at-closed/P.c" \
  <&- > "$TMP_DIR/at-closed/P.out" 2> "$TMP_DIR/at-closed/P.err" || rc=$?
echo "$rc" > "$TMP_DIR/at-closed/P.rc"
same_as_fresh "$TMP_DIR/at-closed" "closed standard input"
not_served_ru "$TMP_DIR/at-closed.ru"
# Inherited extra descriptors (>= 3) are preserved with their exact numbers via SCM_RIGHTS (up to 64 open
# descriptors), so a descriptor-backed `--setup /proc/self/fd/99` compile is served and matches fresh; an
# ordinary `--setup` compile without extra descriptors remains served; and a client exceeding the 64-descriptor
# protocol limit refuses before GO and falls back cleanly to running fresh.
printf '{"name":"P","isModule":false,"importArts":{},"dynlibs":[],"plugins":[],"options":{}}\n' > "$WS/P.setup.json"
python3 -I - "$WS" "$TMP_DIR" "$SOCK" <<'PY'
import os, subprocess, sys
ws, tmp, sock = sys.argv[1], sys.argv[2], sys.argv[3]
setup_path = os.path.join(ws, "P.setup.json")
src_path = os.path.join(ws, "P.lean")
base_env = dict(os.environ)
base_env["SHLVL"] = "1"
base_env.pop("PAPERLEAN_LEAN_SERVER", None)
base_env.pop("PAPERLEAN_LEAN_SERVER_RUSAGE", None)

def run_case(tag, setup_arg, served, extra_fds=()):
    out_dir = os.path.join(tmp, f"at-{tag}")
    os.makedirs(out_dir, exist_ok=True)
    olean = os.path.join(out_dir, "P.olean")
    env = dict(base_env)
    if served:
        env["PAPERLEAN_LEAN_SERVER"] = sock
        env["PAPERLEAN_LEAN_SERVER_RUSAGE"] = os.path.join(tmp, f"at-{tag}.ru")
    cmd = ["lean", "--setup", setup_arg, src_path, "-o", olean]
    opened = []
    try:
        for target_fd in extra_fds:
            with open(setup_path, "rb") as f:
                os.dup2(f.fileno(), target_fd)
            os.set_inheritable(target_fd, True)
            opened.append(target_fd)
        r = subprocess.run(cmd, env=env, pass_fds=tuple(opened), capture_output=True)
    finally:
        for fd in opened:
            try:
                os.close(fd)
            except OSError:
                pass
    assert r.returncode == 0, f"{tag}: rc={r.returncode} out={r.stdout!r} err={r.stderr!r}"
    assert os.path.getsize(olean) > 0, f"{tag}: empty olean"
    return r.stdout, r.stderr, open(olean, "rb").read()

f_out, f_err, f_ol = run_case("fd99-fresh", "/proc/self/fd/99", served=False, extra_fds=(99,))
s_out, s_err, s_ol = run_case("fd99", "/proc/self/fd/99", served=True, extra_fds=(99,))
assert (s_out, s_err, s_ol) == (f_out, f_err, f_ol), "fd99 served output differed from fresh"
c_out, c_err, c_ol = run_case("fdctrl", setup_path, served=True, extra_fds=())
assert (c_out, c_err, c_ol) == (f_out, f_err, f_ol), "ordinary --setup control output differed from fresh"
# > 64 open FDs (67 extra + 0..2 = 70): exceeds protocol limit, must fall back cleanly to fresh before GO.
many_fds = tuple(range(100, 166)) + (99,)
m_out, m_err, m_ol = run_case("fdmany", "/proc/self/fd/99", served=True, extra_fds=many_fds)
assert (m_out, m_err, m_ol) == (f_out, f_err, f_ol), "fdmany fallback output differed from fresh"
PY
served_ru "$TMP_DIR/at-fd99.ru"
served_ru "$TMP_DIR/at-fdctrl.ru"
not_served_ru "$TMP_DIR/at-fdmany.ru"
attempt env fresh FAKE_SERVER_TEST_VARIABLE=1
refused "the environment differs"
cur="$(ulimit -S -n)"
if [ "$cur" = unlimited ]; then lowered=4096; else lowered=$((cur - 1)); fi
( ulimit -S -n "$lowered"; attempt rlimit fresh )
refused "a resource limit differs"
mkdir -p "$TMP_DIR/elsewhere"
# (a compile from another directory is compared with a fresh compile from there: what it writes depends on the working
# directory, whether or not a server is asked)
( cd "$TMP_DIR/elsewhere"; OLDPWD="$START_OLDPWD"; F="$TMP_DIR/fresh-elsewhere"; run_compile "$F"; attempt cwd fresh )
refused "the working directory differs"
# another executable: a copy of `lean` that finds the toolchain's libraries
LEAN_REAL="$(readlink -f "$(command -v lean)")"
mkdir -p "$TMP_DIR/tc/bin"
cp "$LEAN_REAL" "$TMP_DIR/tc/bin/lean"
ln -s "$(dirname "$LEAN_REAL")/../lib" "$TMP_DIR/tc/lib"
CLIENT_LEAN="$TMP_DIR/tc/bin/lean" # (not as a prefix of the call: that would put it in the environment)
attempt exe fresh
CLIENT_LEAN=lean
refused "the executable differs"
attempt same-again served
[ "$(grep -c 'forked child' "$LOG" || true)" = 4 ] || fail "the server forked for a request it should have refused: $(cat "$LOG")"

# CPU affinity: a server pinned to one CPU must refuse clients with a different CPU affinity mask
# before GO (falling back cleanly to fresh with identical output) and serve clients with a matching mask.
SOCK_AFF="$SOCK_DIR/aff"
LOG_AFF="$TMP_DIR/server-aff.log"
python3 -I - "$WS" "$TMP_DIR" "$SOCK_AFF" "$LOG_AFF" <<'PY'
import json, os, pathlib, signal, subprocess, sys, time

ws, tmp, sock, log_path = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
cpus = sorted(os.sched_getaffinity(0))
assert len(cpus) >= 1, cpus

probe_src = pathlib.Path(ws) / "AffProbe.lean"
probe_src.write_text(
    'def affProbe := 1\n'
    '#eval do IO.println (← IO.Process.output { cmd := "python3", '
    'args := #["-I", "-c", "import os; print(sorted(os.sched_getaffinity(0)))"] }).stdout.trimAscii\n'
)

base_env = dict(os.environ)
base_env["SHLVL"] = "1"
base_env.pop("PAPERLEAN_LEAN_SERVER", None)
base_env.pop("PAPERLEAN_LEAN_SERVER_RUSAGE", None)

def pin_fn(cpu):
    def _pin():
        os.sched_setaffinity(0, {cpu})
    return _pin

srv_env = dict(base_env)
srv_env["PAPERLEAN_SERVE_LOG"] = "1"
with open(log_path, "wb") as log_f:
    srv = subprocess.Popen(
        ["lean", "--paperlean-serve", sock],
        cwd=ws,
        env=srv_env,
        stdout=subprocess.DEVNULL,
        stderr=log_f,
        start_new_session=True,
        preexec_fn=pin_fn(cpus[0]),
    )
try:
    for _ in range(100):
        if os.path.exists(sock):
            break
        time.sleep(0.1)
    assert os.path.exists(sock), f"affinity server did not publish {sock}"

    def run_compile(tag, cpu, use_server):
        out_dir = pathlib.Path(tmp) / f"aff-{tag}"
        out_dir.mkdir(parents=True, exist_ok=True)
        olean = str(out_dir / "AffProbe.olean")
        ru = str(out_dir / "ru.json")
        env = dict(base_env)
        if use_server:
            env["PAPERLEAN_LEAN_SERVER"] = sock
            env["PAPERLEAN_LEAN_SERVER_RUSAGE"] = ru
        r = subprocess.run(
            ["lean", str(probe_src), "-o", olean],
            cwd=ws,
            env=env,
            capture_output=True,
            text=True,
            preexec_fn=pin_fn(cpu),
        )
        assert r.returncode == 0, f"{tag}: rc={r.returncode} out={r.stdout!r} err={r.stderr!r}"
        assert r.stdout.strip() == f"[{cpu}]", f"{tag}: expected [{cpu}], got {r.stdout!r}"
        ru_data = json.loads(pathlib.Path(ru).read_text()) if use_server else None
        return r.stdout, r.stderr, pathlib.Path(olean).read_bytes(), ru_data

    # Matching mask: actually served, identical output.
    m_fresh = run_compile("match-fresh", cpus[0], False)
    m_served = run_compile("match-served", cpus[0], True)
    assert m_served[:3] == m_fresh[:3], f"matching affinity served differed: {m_served[:2]} vs {m_fresh[:2]}"
    assert m_served[3].get("served") is True, f"matching affinity not served: {m_served[3]}"

    # Mismatched mask: refused before GO, fresh fallback, identical output.
    if len(cpus) >= 2:
        d_fresh = run_compile("diff-fresh", cpus[1], False)
        d_served = run_compile("diff-served", cpus[1], True)
        assert d_served[:3] == d_fresh[:3], f"mismatched affinity fallback differed: {d_served[:2]} vs {d_fresh[:2]}"
        assert d_served[3] == {"served": False}, f"mismatched affinity should not be served: {d_served[3]}"
finally:
    srv.terminate()
    try:
        srv.wait(timeout=8)
    except subprocess.TimeoutExpired:
        srv.kill()
        srv.wait()

if len(cpus) >= 2:
    log_txt = pathlib.Path(log_path).read_text()
    assert "refused request: the CPU affinity differs" in log_txt, f"missing affinity refusal in log:\n{log_txt}"
PY

# Thirty refusals in a row under `RLIMIT_NOFILE=64` (the clients run under it as well, so that only the environment
# differs), and a served compile after them: the server has kept no descriptor of a refused request.
# Descriptors numbered 64 or more that the test inherited (a CI runner passes one that is not close-on-exec) are
# closed first in both subshells: the client would send it, and the server rightly refuses a descriptor number that
# exceeds RLIMIT_NOFILE. (bash's own descriptor 255 is kept.)
close_high_fds() {
  local f n
  for f in /proc/$BASHPID/fd/*; do
    n=${f##*/}
    if [ "$n" -ge 64 ] 2> /dev/null && [ "$n" != 255 ]; then eval "exec $n>&-"; fi
  done
  return 0
}
leak_case() { # <socket> <log> <refusals> <case prefix>
  local sock="$1" log="$2" k="$3" pre="$4"
  ( close_high_fds; ulimit -S -n 64; server_start "$sock" "$log" PAPERLEAN_SERVE_LOG=1 )
  (
    close_high_fds
    ulimit -S -n 64
    SOCK="$sock"
    LOG="$log"
    for i in $(seq 1 "$k"); do attempt "$pre$i" fresh FAKE_SERVER_TEST_VARIABLE="$i"; done
    attempt "$pre-served" served
  )
  [ "$(grep -c 'refused request: the environment differs' "$log" || true)" = "$k" ] || fail "the server did not refuse $k requests: $(cat "$log")"
  [ "$(grep -c 'forked child' "$log" || true)" = 1 ] || fail "the server forked other than for the last request: $(cat "$log")"
}
SOCK2="$SOCK_DIR/b"
LOG2="$TMP_DIR/server2.log"
leak_case "$SOCK2" "$LOG2" 30 leak
# Control: the same with an inherited descriptor 100 that is not close-on-exec, as on the CI runner.
( exec 100< /dev/null; leak_case "$SOCK_DIR/b100" "$TMP_DIR/server2-fd100.log" 3 leakfd )

# A server that is killed before it accepts: its socket file is left behind, and nobody answers.
kill -KILL "$(cat "$LOG.pid")"
sleep 0.2
[ -S "$SOCK" ] || fail "the killed server removed its socket (the test needs a stale one)"
attempt killed-before fresh

# A server that is killed after it has accepted the request and before it forks (it is made to wait, so that the
# kill comes in time): the client runs the compile itself, and it is not run twice.
SOCK3="$SOCK_DIR/c"
LOG3="$TMP_DIR/server3.log"
server_start "$SOCK3" "$LOG3" PAPERLEAN_SERVE_LOG=1 PAPERLEAN_SERVE_TEST_STALL_BEFORE_FORK_MS=5000
BG="$TMP_DIR/bg"
mkdir -p "$BG"
rm -f "$BG.rc"
setsid -f sh -c 'rc=0; env "$@" || rc=$?; echo $rc > "$0.rc"' "$BG" env SHLVL=1 PAPERLEAN_LEAN_SERVER="$SOCK3" PAPERLEAN_LEAN_SERVER_RUSAGE="$TMP_DIR/bg.ru" \
  lean "$WS/P.lean" -o "$BG/P.olean" -i "$BG/P.ilean" -c "$BG/P.c" > "$BG/P.out" 2> "$BG/P.err"
sleep 1.5
kill -KILL "$(cat "$LOG3.pid")"
for n in $(seq 1 300); do [ -e "$BG.rc" ] && break; sleep 0.1; done
[ -e "$BG.rc" ] || fail "the client of a killed server did not finish"
cp "$BG.rc" "$BG/P.rc"
same_as_fresh "$BG" "killed-after-accept"
not_served_ru "$TMP_DIR/bg.ru"
[ "$(grep -c 'forked child' "$LOG3" || true)" = 0 ] || fail "the killed server forked"

# Stale prepared data while a server lives (chmod on prepared package, then re-prepare):
# 1) Start a server with validated `paperlean env` variables; verify a served compile succeeds.
# 2) `chmod a-w` on the prepared dependency's `.olean` while the server is still alive: `paperlean env` reports stale
#    (exit 1, empty stdout), and a served compile on the live server still succeeds with zero crash and byte-identical
#    outputs to a fresh compile (the forked child opens packs lazily and runs the exact Bug 1 fallback).
# 3) Restore write permission, modify and rebuild dep, and re-run `paperlean prepare`: the old server refuses clients
#    carrying the updated `paperlean env` variables (`the environment differs`), and the client falls back cleanly.
STALE_WS="$TMP_DIR/stale-ws"
STALE_DEP="$TMP_DIR/stale-dep"
mkdir -p "$STALE_WS" "$STALE_DEP/SDep"
cat > "$STALE_DEP/lakefile.toml" <<'END'
name = "sdep"
defaultTargets = ["SDep"]
[[lean_lib]]
name = "SDep"
END
printf 'def sdepVal : Nat := 41\n' > "$STALE_DEP/SDep.lean"
cat > "$STALE_WS/lakefile.toml" <<'END'
name = "sroot"
defaultTargets = ["SRoot"]
[[require]]
name = "sdep"
path = "../stale-dep"
[[lean_lib]]
name = "SRoot"
END
printf 'import SDep\ndef srootVal : Nat := sdepVal + 1\n#eval srootVal\n' > "$STALE_WS/SRoot.lean"
(
  cd "$STALE_WS"
  run lake build SDep
  run lake paperlean prepare
)
STALE_ENV1="$TMP_DIR/stale-env1.json"
( cd "$STALE_WS" && lake paperlean env --json > "$STALE_ENV1" ) || fail "paperlean env failed on fresh prepare"
STALE_LP="$(cd "$STALE_WS" && lake env sh -c 'printf %s "$LEAN_PATH"')"
eval "$(python3 -I - "$STALE_ENV1" <<'PY'
import json, shlex, sys
d = json.load(open(sys.argv[1]))
assert d.get("LEAN_OLEAN_PACK") and d.get("PAPERLEAN_DATA_ID"), d
for k, v in d.items():
    print(f"ENV1_{k}={shlex.quote(v)}")
PY
)"
SOCK4="$SOCK_DIR/stale"
LOG4="$TMP_DIR/server4.log"
(
  cd "$STALE_WS"
  server_start "$SOCK4" "$LOG4" PAPERLEAN_SERVE_LOG=1 \
    LEAN_PATH="$STALE_LP" LEAN_OLEAN_PACK="$ENV1_LEAN_OLEAN_PACK" \
    LEAN_IMPORT_IMAGE="${ENV1_LEAN_IMPORT_IMAGE:-}" PAPERLEAN_NATIVE_LIBS="${ENV1_PAPERLEAN_NATIVE_LIBS:-}" \
    PAPERLEAN_DATA_ID="$ENV1_PAPERLEAN_DATA_ID" PAPERLEAN_REUSE=1
  mkdir -p "$TMP_DIR/st-fresh1" "$TMP_DIR/st-srv1"
  env SHLVL=1 LEAN_PATH="$STALE_LP" lean SRoot.lean -o "$TMP_DIR/st-fresh1/SRoot.olean" -i "$TMP_DIR/st-fresh1/SRoot.ilean" -c "$TMP_DIR/st-fresh1/SRoot.c" > "$TMP_DIR/st-fresh1/SRoot.out" 2> "$TMP_DIR/st-fresh1/SRoot.err"
  env SHLVL=1 LEAN_PATH="$STALE_LP" LEAN_OLEAN_PACK="$ENV1_LEAN_OLEAN_PACK" \
    LEAN_IMPORT_IMAGE="${ENV1_LEAN_IMPORT_IMAGE:-}" PAPERLEAN_NATIVE_LIBS="${ENV1_PAPERLEAN_NATIVE_LIBS:-}" \
    PAPERLEAN_DATA_ID="$ENV1_PAPERLEAN_DATA_ID" PAPERLEAN_REUSE=1 \
    PAPERLEAN_LEAN_SERVER="$SOCK4" PAPERLEAN_LEAN_SERVER_RUSAGE="$TMP_DIR/st-srv1.ru" \
    lean SRoot.lean -o "$TMP_DIR/st-srv1/SRoot.olean" -i "$TMP_DIR/st-srv1/SRoot.ilean" -c "$TMP_DIR/st-srv1/SRoot.c" > "$TMP_DIR/st-srv1/SRoot.out" 2> "$TMP_DIR/st-srv1/SRoot.err"
  served_ru "$TMP_DIR/st-srv1.ru" "$LOG4"
  for e in olean ilean c out err; do cmp "$TMP_DIR/st-fresh1/SRoot.$e" "$TMP_DIR/st-srv1/SRoot.$e" || fail "stale-pre: $e differs"; done

  # Now chmod the prepared package .olean while the server is still alive!
  chmod a-w "$STALE_DEP/.lake/build/lib/lean/SDep.olean"
  st_rc=0; st_out="$(lake paperlean env --json 2>/dev/null)" || st_rc=$?
  [ "$st_rc" = 1 ] && [ -z "$st_out" ] || fail "paperlean env after chmod: expected rc=1 empty stdout, got rc=$st_rc out=$st_out"
  mkdir -p "$TMP_DIR/st-srv-chmod"
  env SHLVL=1 LEAN_PATH="$STALE_LP" LEAN_OLEAN_PACK="$ENV1_LEAN_OLEAN_PACK" \
    LEAN_IMPORT_IMAGE="${ENV1_LEAN_IMPORT_IMAGE:-}" PAPERLEAN_NATIVE_LIBS="${ENV1_PAPERLEAN_NATIVE_LIBS:-}" \
    PAPERLEAN_DATA_ID="$ENV1_PAPERLEAN_DATA_ID" PAPERLEAN_REUSE=1 \
    PAPERLEAN_LEAN_SERVER="$SOCK4" PAPERLEAN_LEAN_SERVER_RUSAGE="$TMP_DIR/st-srv-chmod.ru" \
    lean SRoot.lean -o "$TMP_DIR/st-srv-chmod/SRoot.olean" -i "$TMP_DIR/st-srv-chmod/SRoot.ilean" -c "$TMP_DIR/st-srv-chmod/SRoot.c" > "$TMP_DIR/st-srv-chmod/SRoot.out" 2> "$TMP_DIR/st-srv-chmod/SRoot.err"
  served_ru "$TMP_DIR/st-srv-chmod.ru" "$LOG4"
  for e in olean ilean c out err; do cmp "$TMP_DIR/st-fresh1/SRoot.$e" "$TMP_DIR/st-srv-chmod/SRoot.$e" || fail "stale-chmod: $e differs"; done

  # Re-prepare after changing SDep: old server must refuse the updated env and client falls back cleanly.
  chmod u+w "$STALE_DEP/.lake/build/lib/lean/SDep.olean"
  printf 'def sdepVal : Nat := 99\n' > "$STALE_DEP/SDep.lean"
  run lake build SDep
  run lake paperlean prepare
  STALE_ENV2="$TMP_DIR/stale-env2.json"
  lake paperlean env --json > "$STALE_ENV2" || fail "paperlean env failed after re-prepare"
  eval "$(python3 -I - "$STALE_ENV2" <<'PY'
import json, shlex, sys
d = json.load(open(sys.argv[1]))
for k, v in d.items():
    print(f"ENV2_{k}={shlex.quote(v)}")
PY
)"
  [ "$ENV2_PAPERLEAN_DATA_ID" != "$ENV1_PAPERLEAN_DATA_ID" ] || fail "PAPERLEAN_DATA_ID did not change after re-prepare"
  mkdir -p "$TMP_DIR/st-fresh2" "$TMP_DIR/st-srv-reprep"
  env SHLVL=1 LEAN_PATH="$STALE_LP" lean SRoot.lean -o "$TMP_DIR/st-fresh2/SRoot.olean" -i "$TMP_DIR/st-fresh2/SRoot.ilean" -c "$TMP_DIR/st-fresh2/SRoot.c" > "$TMP_DIR/st-fresh2/SRoot.out" 2> "$TMP_DIR/st-fresh2/SRoot.err"
  env SHLVL=1 LEAN_PATH="$STALE_LP" LEAN_OLEAN_PACK="$ENV2_LEAN_OLEAN_PACK" \
    LEAN_IMPORT_IMAGE="${ENV2_LEAN_IMPORT_IMAGE:-}" PAPERLEAN_NATIVE_LIBS="${ENV2_PAPERLEAN_NATIVE_LIBS:-}" \
    PAPERLEAN_DATA_ID="$ENV2_PAPERLEAN_DATA_ID" PAPERLEAN_REUSE=1 \
    PAPERLEAN_LEAN_SERVER="$SOCK4" PAPERLEAN_LEAN_SERVER_RUSAGE="$TMP_DIR/st-srv-reprep.ru" \
    lean SRoot.lean -o "$TMP_DIR/st-srv-reprep/SRoot.olean" -i "$TMP_DIR/st-srv-reprep/SRoot.ilean" -c "$TMP_DIR/st-srv-reprep/SRoot.c" > "$TMP_DIR/st-srv-reprep/SRoot.out" 2> "$TMP_DIR/st-srv-reprep/SRoot.err"
  not_served_ru "$TMP_DIR/st-srv-reprep.ru" "$LOG4"
  for e in olean ilean c out err; do cmp "$TMP_DIR/st-fresh2/SRoot.$e" "$TMP_DIR/st-srv-reprep/SRoot.$e" || fail "stale-reprep: $e differs"; done
  grep -q "refused request: the environment differs" "$LOG4" || fail "old server did not refuse updated prepared env: $(cat "$LOG4")"
  kill -TERM "$(cat "$LOG4.pid")" 2>/dev/null || true
)
