# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Tests how the fork server of `lean` (`src/util/paperlean_server.cpp`) treats signals: SIGINT, SIGTERM and SIGHUP sent
# to a client that waits for a served compile are forwarded to the child, and the client dies of the same signal, as a
# fresh `lean` does, with the compile stopped; a client that is killed (SIGKILL) makes the server kill its child; a
# server that gets SIGTERM drains (the compile that runs ends, its client gets the exit code 0, the server ends with
# 0 and removes its socket); a server that is killed makes the client exit with 70, without running the compile again,
# and its child dies. Each compile writes `started.N` and, three seconds later unless it is stopped, `marker.N`.
case "$(uname -s)" in Linux) ;; *) return 0 ;; esac

# Sockets live in a directory with a short path (a socket path has at most 107 bytes).
SOCK_DIR="$(cd "$TMP_DIR" && pwd -P)/s"
[ ${#SOCK_DIR} -le 70 ] || SOCK_DIR="$(mktemp -d "${LEAN_TEST_SOCKET_DIR:-/tmp}/lean-srv.XXXXXX")"
mkdir -p "$SOCK_DIR"

kill_servers() {
  local d c
  for d in /proc/[0-9]*; do
    c="$(tr '\0' ' ' 2> /dev/null < "$d/cmdline")" || continue
    case "$c" in *"--paperlean-serve $SOCK_DIR/"*) kill -KILL "${d#/proc/}" 2> /dev/null || true ;; esac
  done
}
trap 'kill_servers; rm -rf "$TMP_DIR" "$SOCK_DIR"' EXIT

WS="$(cd "$TMP_DIR" && pwd -P)/ws"
mkdir -p "$WS/lib"
cd "$WS"
export LEAN_PATH="$WS/lib"

# (The processes are started by Python, the server and the clients alike, so that they have the same signal
# dispositions and the clients can be signalled: a background command of a shell script ignores SIGINT.)
run python3 -I - "$(command -v lean)" "$WS" "$SOCK_DIR" << 'PY'
import os, signal, subprocess, sys, time

lean, ws, sock_dir = sys.argv[1:4]
os.chdir(ws)
for s in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP, signal.SIGQUIT):
    signal.signal(s, signal.SIG_DFL)
env = dict(os.environ)
failures = []


def check(cond, what):
    print(("ok: " if cond else "FAILED: ") + what)
    if not cond:
        failures.append(what)


def source(n, ms):
    with open("S%d.lean" % n, "w") as f:
        f.write('def x := 1\n#eval show IO Unit from do\n  IO.FS.writeFile "started.%d" "x"\n  IO.sleep %d\n'
                '  IO.FS.writeFile "marker.%d" "done"\n' % (n, ms, n))


def start_server(name):
    sock = os.path.join(sock_dir, name)
    p = subprocess.Popen([lean, "--paperlean-serve", sock], env=env, cwd=ws, start_new_session=True,
                         stdout=open(name + ".sout", "w"), stderr=open(name + ".serr", "w"))
    for _ in range(100):
        if os.path.exists(sock):
            return p, sock
        time.sleep(0.1)
    raise SystemExit("the server %s did not start: %s" % (name, open(name + ".serr").read()))


def client(n, sock, ms=3000):
    source(n, ms)
    e = dict(env)
    if sock:
        e["PAPERLEAN_LEAN_SERVER"] = sock
        e["PAPERLEAN_LEAN_SERVER_RUSAGE"] = "ru%d.json" % n
    return subprocess.Popen([lean, "S%d.lean" % n, "-o", "S%d.olean" % n], env=e, cwd=ws,
                            stdout=open("c%d.out" % n, "w"), stderr=open("c%d.err" % n, "w"))


def wait_for(path, secs=60):
    end = time.time() + secs
    while time.time() < end:
        if os.path.exists(path):
            return True
        time.sleep(0.05)
    return False


def served(n):
    try:
        return '"served":true' in open("ru%d.json" % n).read()
    except OSError:
        return False


srv_a, sock_a = start_server("a")
srv_b, sock_b = start_server("b")
srv_c, sock_c = start_server("c")

# 1. SIGINT, SIGTERM, SIGHUP to a fresh client and to a served one: the same death
cases = {}
for sig in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
    for mode, n in (("fresh", 10 * int(sig) + 1), ("served", 10 * int(sig) + 2)):
        cases[(sig, mode)] = (n, client(n, sock_a if mode == "served" else None))
# 2. a served client that is killed
n_kill, c_kill = 90, client(90, sock_a)
# 3. a server that gets SIGTERM while its child compiles
n_drain, c_drain = 91, client(91, sock_b, ms=1500)
# 4. a server that is killed while its child compiles
n_lost, c_lost = 92, client(92, sock_c)

for (sig, mode), (n, c) in cases.items():
    check(wait_for("started.%d" % n), "%s %s: the compile started" % (sig.name, mode))
for n in (n_kill, n_drain, n_lost):
    check(wait_for("started.%d" % n), "the compile %d started" % n)

for (sig, mode), (n, c) in cases.items():
    c.send_signal(sig)
c_kill.kill()
srv_b.send_signal(signal.SIGTERM)
srv_c.kill()

for (sig, mode), (n, c) in cases.items():
    try:
        rc = c.wait(timeout=30)
    except subprocess.TimeoutExpired:
        c.kill()
        rc = None
    check(rc == -int(sig), "%s %s: the client died of the signal (exit status %s)" % (sig.name, mode, rc))
    if mode == "served":
        check(served(n), "%s served: the resource usage was written" % sig.name)

# the draining server: the compile ends, the client gets its exit code, the server ends with 0
try:
    rc = c_drain.wait(timeout=30)
except subprocess.TimeoutExpired:
    c_drain.kill()
    rc = None
check(rc == 0, "the client of the draining server got the exit code 0 (got %s)" % rc)
check(served(n_drain), "the compile of the draining server was served")
check(wait_for("marker.%d" % n_drain, 10), "the compile of the draining server ran to its end")
try:
    rc = srv_b.wait(timeout=30)
except subprocess.TimeoutExpired:
    srv_b.kill()
    rc = None
check(rc == 0, "the server that got SIGTERM ended with 0 (got %s)" % rc)
check(not os.path.exists(sock_b), "the server that got SIGTERM removed its socket")

# the killed server: the client says so and exits with 70
try:
    rc = c_lost.wait(timeout=30)
except subprocess.TimeoutExpired:
    c_lost.kill()
    rc = None
check(rc == 70, "the client of the killed server exited with 70 (got %s)" % rc)
check("lost" in open("c%d.err" % n_lost).read(), "the client of the killed server said that it was lost")
c_kill.wait(timeout=30)

# the other server went on serving, and every stopped compile stays stopped
c_after = client(93, sock_a, ms=0)
check(c_after.wait(timeout=60) == 0 and served(93), "the server went on serving after a client was killed")
time.sleep(4)
for (sig, mode), (n, c) in cases.items():
    check(not os.path.exists("marker.%d" % n), "%s %s: the compile was stopped" % (sig.name, mode))
check(not os.path.exists("marker.%d" % n_kill), "the child of the killed client was killed")
check(not os.path.exists("marker.%d" % n_lost), "the child of the killed server died with it")
srv_a.send_signal(signal.SIGTERM)
check(srv_a.wait(timeout=30) == 0, "the server that was idle ended with 0")
if failures:
    sys.exit("%d checks failed" % len(failures))
PY
