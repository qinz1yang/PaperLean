/*
Copyright (c) 2026 PaperLean contributors.
Released under Apache 2.0 license as described in the file LICENSE.
*/
#include "util/paperlean_server.h"

// PaperLean: an exact fork server inside `lean`. See `util/paperlean_server.h` for the commands.
//
// What is served. A fresh `lean <file.lean> ...` does a fixed amount of work before it looks at its command line
// (`lean_main` up to `lean_enable_initializer_execution()`: the Lean library's initializers, the registrations of
// the builtin tables, `init_search_path`). The server does that once and forks a child per compile at that point.
// The child continues with exactly the code that follows the fork point in `lean_main`. Nothing a compile can see
// differs from a fresh process, because
//
//  * every input that the code before the fork point reads is compared with the request's, and any difference makes
//    the server refuse, so that the client runs a fresh `lean`: the environment (the initializers read `PAPERLEAN_*`
//    and `LEAN_*` variables, mimalloc `MIMALLOC_*`, the loader `LD_*`; all entries are compared, by name, except the
//    ones that only this file reads: `PAPERLEAN_LEAN_SERVER`, `PAPERLEAN_LEAN_SERVER_RUSAGE`, `PAPERLEAN_SERVE_*`, and
//    `_` and `PWD`, which `lean` does not read before the fork point and the working directory below covers; a name
//    that occurs twice is never equal, as `getenv` would depend on the order), the working
//    directory (relative search path entries), the umask, every resource limit (`RLIMIT_STACK` is read by
//    `save_stack_info`), the signal mask and every signal's disposition (the runtime installs handlers if the
//    inherited disposition is the default), the identity of the executable (the `/proc/self/exe` path that
//    `IO.appDir` and the builtin search path use, and device, inode, size and modification time), every
//    object the loader mapped (the code is in `libleanshared`, not in `lean`), and the CPU affinity mask;
//  * the child then installs the request's state, so that it is the client's: the environment is the client's
//    entries, in its order, as a fresh process has them; the working directory, umask, resource limits, signal
//    dispositions of the signals the server handles itself and the signal mask; all of the client's open file
//    descriptors (0, 1, 2 and any inherited descriptors `>= 3`, up to `k_max_fds`) are passed over `SCM_RIGHTS`
//    and installed at their exact descriptor numbers, and every other descriptor is closed (a client with a closed
//    standard descriptor or more than `k_max_fds` open descriptors runs locally instead of being served);
//  * libuv's default loop is created in the child (`lean_paperlean_start_deferred_libuv_loop`, `runtime/uv/event_loop.cpp`),
//    after the request is installed, not in the server: the server has no loop descriptors and no io_uring submission
//    queue thread, so that it has exactly one thread (checked in `/proc/self/task` before every fork) and the child
//    has the loop a fresh process has, created in the same state of the process (before the code after the fork point);
//  * a request is served only if its command line is an ordinary compile (below, with the arguments Lake adds) and
//    none of the variables that make `lean` print timings or diagnostics is set (`PAPERLEAN_IMPORT_TIMING`,
//    `PAPERLEAN_DIAG_*`): profile output is not served.
//
// What differs, and cannot reach the output of a compile: process, parent, process group and session ids; the
// `/proc/self/cmdline` and `/proc/self/environ` the kernel keeps (the C-level `argv` and `environ` are the client's);
// the controlling terminal and nice value of the server; the address space layout and allocator
// arenas; descriptors the server held (all closed); the pid namespace; the lifetime of the process (the server
// may be killed, then the child dies with it and the client exits with 70, without running the compile again);
// the seed of `IO.rand` (`IO.stdGenRef`, `Init/Data/Random.lean`), which a process draws from the operating system
// while it initializes: the children of one server have the seed of the server, where fresh processes draw their own.
// A compile that uses `IO.rand` is not reproducible with a fresh `lean` either.
//
// Protocol (version 1, `k_magic`). Frames are `{magic, kind, length}` (three native `uint32`) and a payload.
//   client -> server  REQUEST (with open descriptors in `SCM_RIGHTS`): argv, environment, cwd, umask, limits,
//                     signal state, executable identity, CPU affinity. The server checks everything and answers
//   server -> client  REFUSED (reason): the client runs the compile itself; or
//   server -> client  FORKED (pid): the server has forked a child, which waits for the client's GO.
//   client -> server  GO: from here the client is committed and never runs the compile itself.
//                     Until GO arrives the child does nothing, and the server kills it if the connection ends.
//   client -> server  SIGNAL (n), n in {SIGHUP, SIGINT, SIGQUIT, SIGTERM}: the server sends n to the child.
//   server -> client  EXIT (wait status, resource usage of the child from `wait4`).
// The client reconstructs the exit: `exit(code)` or the same signal. If the connection to the server ends after GO,
// the compile is not run again: the client reports it and exits with 70. A client that dies makes the server kill
// its child (the death of a fresh `lean` could not be followed by more output either).

#if defined(__linux__) && !defined(LEAN_EMSCRIPTEN)

#include <algorithm>
#include <cerrno>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <utility>
#include <vector>
#include <dirent.h>
#include <fcntl.h>
#include <link.h>
#include <poll.h>
#include <sched.h>
#include <signal.h>
#include <sys/prctl.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/time.h>
#include <sys/types.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#ifndef RENAME_NOREPLACE
#define RENAME_NOREPLACE (1 << 0)
#endif

extern char ** environ;

namespace lean {
namespace paperlean_server {
namespace {

using std::string;
using std::vector;

constexpr uint32_t k_magic = 0x31534c50u; // "PLS1"
enum : uint32_t { k_request = 1, k_refused = 2, k_forked = 3, k_go = 4, k_signal = 5, k_exit = 6 };
constexpr size_t k_max_payload = 16u << 20;
constexpr size_t k_max_fds = 64;     // maximum open descriptors transferred via SCM_RIGHTS (Linux SCM_MAX_FD is 253)
constexpr int k_handshake_ms = 5000; // the client waits this long for the server's answer before it runs the compile itself
constexpr int k_nsig = 64;           // signals 1..64 (32 and 33 belong to glibc and are not examined)

struct frame_header {
    uint32_t magic;
    uint32_t kind;
    uint32_t len;
};

// ---------------------------------------------------------------------------------------------------------------
// Encoding

void put32(string & b, uint32_t v) { b.append(reinterpret_cast<char const *>(&v), sizeof v); }
void put64(string & b, uint64_t v) { b.append(reinterpret_cast<char const *>(&v), sizeof v); }
void put_str(string & b, string const & s) { put32(b, static_cast<uint32_t>(s.size())); b += s; }

struct reader {
    char const * p;
    char const * e;
    bool ok = true;
    reader(string const & s) : p(s.data()), e(s.data() + s.size()) {}
    uint32_t u32() {
        uint32_t v = 0;
        if (e - p < 4) { ok = false; return 0; }
        memcpy(&v, p, 4); p += 4; return v;
    }
    uint64_t u64() {
        uint64_t v = 0;
        if (e - p < 8) { ok = false; return 0; }
        memcpy(&v, p, 8); p += 8; return v;
    }
    string str() {
        uint32_t n = u32();
        if (!ok || static_cast<size_t>(e - p) < n) { ok = false; return string(); }
        string s(p, n); p += n; return s;
    }
};

// ---------------------------------------------------------------------------------------------------------------
// The inputs that initialization reads

struct file_id {
    string path;
    uint64_t dev = 0, ino = 0, size = 0;
    int64_t sec = 0, nsec = 0;
    bool operator==(file_id const & o) const {
        return path == o.path && dev == o.dev && ino == o.ino && size == o.size && sec == o.sec && nsec == o.nsec;
    }
    bool operator!=(file_id const & o) const { return !(*this == o); }
};

file_id identify(string const & name, char const * stat_path) {
    file_id f;
    f.path = name;
    struct stat st;
    if (stat(stat_path, &st) == 0) {
        f.dev = st.st_dev; f.ino = st.st_ino; f.size = static_cast<uint64_t>(st.st_size);
        f.sec = st.st_mtim.tv_sec; f.nsec = st.st_mtim.tv_nsec;
    }
    return f;
}

struct rlimit_entry {
    uint32_t resource;
    uint64_t cur, max;
    bool operator==(rlimit_entry const & o) const { return resource == o.resource && cur == o.cur && max == o.max; }
};

struct inputs {
    vector<string> env;           // all entries, in order
    string cwd;
    uint32_t umask_bits = 0;
    vector<rlimit_entry> rlimits;
    uint64_t blocked = 0;         // signal mask: bit n-1 is signal n
    vector<uint8_t> sigkind;      // signals 1..64: 0 default, 1 ignored, 2 handler, 255 not examined
    file_id exe;                  // the path of `/proc/self/exe` and the file it names
    vector<file_id> objs;         // the other objects the loader mapped, in load order
    vector<uint8_t> affinity;     // trimmed Linux CPU affinity mask (non-empty)
};

template <size_t N> bool has_prefix(string const & s, char const (&p)[N]) { return s.compare(0, N - 1, p) == 0; }
// `NAME` or `NAME=...`
template <size_t N> bool env_is(string const & e, char const (&name)[N]) {
    return e.compare(0, N - 1, name) == 0 && (e.size() == N - 1 || e[N - 1] == '=');
}

// Variables that only this file reads, or that `lean` reads only after the fork point (per-module
// heartbeat output paths set by Lake; `src/paperlean/heartbeats.cpp` reads them lazily per child PID).
// `PWD` and `_` are set by shells, not read; the working directory is compared itself.
bool env_excluded(string const & e) {
    return env_is(e, "PAPERLEAN_LEAN_SERVER") || env_is(e, "PAPERLEAN_LEAN_SERVER_RUSAGE") || env_is(e, "_") ||
           env_is(e, "PWD") || has_prefix(e, "PAPERLEAN_SERVE_") ||
           env_is(e, "PAPERLEAN_HEARTBEATS_FILE") || env_is(e, "PAPERLEAN_HEARTBEATS_KEY") ||
           env_is(e, "PAPERLEAN_HEARTBEATS_OPTIONAL");
}

// Variables that make `lean` print timings or statistics of its own run: not served.
bool env_unserved(string const & e) {
    // (`PAPERLEAN_NATIVE_STATS`, which `paperlean build` sets, is served: the compile appends its statistics to the
    // file it names after the fork point, as a fresh run does)
    return env_is(e, "PAPERLEAN_IMPORT_TIMING") || has_prefix(e, "PAPERLEAN_DIAG_");
}

// The entries that are compared, by name. False if a name occurs twice: `getenv` then depends on the order, which
// shells do not keep, so such an environment is never compared equal.
bool env_compared(vector<string> const & env, vector<std::pair<string, string>> & out) {
    for (auto const & e : env)
        if (!env_excluded(e)) out.emplace_back(e.substr(0, e.find('=')), e);
    std::sort(out.begin(), out.end());
    for (size_t i = 1; i < out.size(); ++i)
        if (out[i].first == out[i - 1].first) return false;
    return true;
}

// The initialization reads variables by name, so the order of the entries does not matter; the child gets the
// client's entries in the client's order anyway.
bool env_equal(vector<string> const & a, vector<string> const & b) {
    vector<std::pair<string, string>> x, y;
    return env_compared(a, x) && env_compared(b, y) && x == y;
}

// What is different between the server's inputs and a request's, or "".
string differs(inputs const & s, inputs const & r) {
    if (!env_equal(s.env, r.env)) return "the environment differs";
    if (s.cwd != r.cwd) return "the working directory differs";
    if (s.umask_bits != r.umask_bits) return "the umask differs";
    if (s.rlimits != r.rlimits) return "a resource limit differs";
    if (s.blocked != r.blocked) return "the signal mask differs";
    if (s.sigkind != r.sigkind) return "a signal disposition differs";
    if (s.exe != r.exe) return "the executable differs";
    if (s.objs != r.objs) return "a loaded library differs";
    if (s.affinity.empty() || r.affinity.empty()) return "cannot verify CPU affinity";
    if (s.affinity != r.affinity) return "the CPU affinity differs";
    return string();
}

bool capture_affinity(vector<uint8_t> & out) {
    out.clear();
    size_t sz = sizeof(cpu_set_t);
    if (sz < 128) sz = 128;
    while (sz <= 65536) {
        vector<uint8_t> buf(sz, 0);
        if (sched_getaffinity(0, sz, reinterpret_cast<cpu_set_t *>(buf.data())) == 0) {
            while (!buf.empty() && buf.back() == 0) buf.pop_back();
            if (buf.empty()) return false;
            out = std::move(buf);
            return true;
        }
        if (errno != EINVAL) return false;
        sz *= 2;
    }
    return false;
}

struct dl_state {
    vector<file_id> * objs;
};

int dl_cb(struct dl_phdr_info * info, size_t, void * data) {
    // (the main program has an empty name, the vdso a name that is no path)
    if (info->dlpi_name && info->dlpi_name[0] == '/')
        static_cast<dl_state *>(data)->objs->push_back(identify(info->dlpi_name, info->dlpi_name));
    return 0;
}

// Captures the process's inputs. `saved` (signals 0..64) gets the dispositions themselves.
bool capture_inputs(inputs & in, struct sigaction * saved) {
    for (char ** e = environ; e && *e; ++e) in.env.emplace_back(*e);
    char buf[PATH_MAX + 1];
    if (!getcwd(buf, sizeof buf)) return false;
    in.cwd = buf;
    mode_t m = umask(0);
    umask(m);
    in.umask_bits = m;
    for (int r = 0; r < 16; ++r) {
        struct rlimit rl;
        if (getrlimit(static_cast<decltype(RLIMIT_CPU)>(r), &rl) == 0)
            in.rlimits.push_back({static_cast<uint32_t>(r), static_cast<uint64_t>(rl.rlim_cur), static_cast<uint64_t>(rl.rlim_max)});
    }
    sigset_t cur;
    if (sigprocmask(SIG_BLOCK, nullptr, &cur) != 0) return false;
    for (int s = 1; s <= k_nsig; ++s)
        if (sigismember(&cur, s) == 1) in.blocked |= uint64_t(1) << (s - 1);
    in.sigkind.assign(k_nsig, 255);
    for (int s = 1; s <= k_nsig; ++s) {
        struct sigaction sa;
        if (sigaction(s, nullptr, &sa) != 0) continue;
        if (saved) saved[s] = sa;
        if ((sa.sa_flags & SA_SIGINFO) || (sa.sa_handler != SIG_DFL && sa.sa_handler != SIG_IGN)) in.sigkind[s - 1] = 2;
        else in.sigkind[s - 1] = sa.sa_handler == SIG_IGN ? 1 : 0;
    }
    ssize_t n = readlink("/proc/self/exe", buf, PATH_MAX);
    if (n <= 0) return false;
    in.exe = identify(string(buf, static_cast<size_t>(n)), "/proc/self/exe");
    dl_state st{&in.objs};
    dl_iterate_phdr(dl_cb, &st);
    if (!capture_affinity(in.affinity)) return false;
    return true;
}

void encode_file(string & b, file_id const & f) {
    put_str(b, f.path); put64(b, f.dev); put64(b, f.ino); put64(b, f.size);
    put64(b, static_cast<uint64_t>(f.sec)); put64(b, static_cast<uint64_t>(f.nsec));
}

file_id decode_file(reader & r) {
    file_id f;
    f.path = r.str(); f.dev = r.u64(); f.ino = r.u64(); f.size = r.u64();
    f.sec = static_cast<int64_t>(r.u64()); f.nsec = static_cast<int64_t>(r.u64());
    return f;
}

struct request_data {
    vector<string> argv;
    inputs in;
    vector<uint32_t> fd_nums; // sorted open descriptor numbers to install in the child (always begins with 0, 1, 2)
};

void encode_request(string & b, vector<string> const & argv, inputs const & in, vector<int> const & fds) {
    put32(b, static_cast<uint32_t>(argv.size()));
    for (auto & a : argv) put_str(b, a);
    put32(b, static_cast<uint32_t>(in.env.size()));
    for (auto & e : in.env) put_str(b, e);
    put_str(b, in.cwd);
    put32(b, in.umask_bits);
    put32(b, static_cast<uint32_t>(in.rlimits.size()));
    for (auto & r : in.rlimits) { put32(b, r.resource); put64(b, r.cur); put64(b, r.max); }
    put64(b, in.blocked);
    put32(b, static_cast<uint32_t>(in.sigkind.size()));
    b.append(reinterpret_cast<char const *>(in.sigkind.data()), in.sigkind.size());
    encode_file(b, in.exe);
    put32(b, static_cast<uint32_t>(in.objs.size()));
    for (auto & o : in.objs) encode_file(b, o);
    put32(b, static_cast<uint32_t>(in.affinity.size()));
    b.append(reinterpret_cast<char const *>(in.affinity.data()), in.affinity.size());
    put32(b, static_cast<uint32_t>(fds.size()));
    for (int f : fds) put32(b, static_cast<uint32_t>(f));
}

bool decode_request(string const & payload, request_data & rq) {
    reader r(payload);
    uint32_t n = r.u32();
    for (uint32_t i = 0; r.ok && i < n; ++i) rq.argv.push_back(r.str());
    n = r.u32();
    for (uint32_t i = 0; r.ok && i < n; ++i) rq.in.env.push_back(r.str());
    rq.in.cwd = r.str();
    rq.in.umask_bits = r.u32();
    n = r.u32();
    for (uint32_t i = 0; r.ok && i < n; ++i) {
        rlimit_entry e;
        e.resource = r.u32(); e.cur = r.u64(); e.max = r.u64();
        rq.in.rlimits.push_back(e);
    }
    rq.in.blocked = r.u64();
    n = r.u32();
    if (!r.ok || n != static_cast<uint32_t>(k_nsig) || static_cast<size_t>(r.e - r.p) < n) return false;
    rq.in.sigkind.assign(reinterpret_cast<uint8_t const *>(r.p), reinterpret_cast<uint8_t const *>(r.p) + n);
    r.p += n;
    rq.in.exe = decode_file(r);
    n = r.u32();
    for (uint32_t i = 0; r.ok && i < n; ++i) rq.in.objs.push_back(decode_file(r));
    n = r.u32();
    if (!r.ok || n == 0 || n > 65536 || static_cast<size_t>(r.e - r.p) < n) return false;
    rq.in.affinity.assign(reinterpret_cast<uint8_t const *>(r.p), reinterpret_cast<uint8_t const *>(r.p) + n);
    r.p += n;
    n = r.u32();
    if (!r.ok || n < 3 || n > k_max_fds) return false;
    rq.fd_nums.reserve(n);
    for (uint32_t i = 0; r.ok && i < n; ++i) {
        uint32_t fn = r.u32();
        if (i < 3 && fn != i) return false;
        if (i > 0 && fn <= rq.fd_nums.back()) return false;
        rq.fd_nums.push_back(fn);
    }
    return r.ok && r.p == r.e;
}

// ---------------------------------------------------------------------------------------------------------------
// The compile commands that are served: `lean <file>.lean [-o f] [-i f] [-c f] [--setup f] [--json]`, each option
// at most once, its value a separate argument that does not start with `-`. Anything else (every `-D`, `--stdin`,
// `--server`, `-P`, `-a`, `--run`, `-R`, ...) is run by the client itself.

bool ordinary_compile(vector<string> const & a) {
    // (also what Lake gives a compile: `-R <root>`, `-b <bitcode>`, and options `-D name=value` or `-Dname=value`;
    // `lean` reads every argument only after the fork point, so a request differs from a fresh run in nothing)
    bool file = false, o = false, i = false, c = false, setup = false, json = false, b = false, root = false;
    for (size_t k = 1; k < a.size(); ++k) {
        string const & x = a[k];
        auto value = [&](bool & seen) {
            if (seen || k + 1 >= a.size()) return false;
            string const & v = a[k + 1];
            if (v.empty() || v[0] == '-') return false;
            seen = true; ++k;
            return true;
        };
        if (x == "-o") { if (!value(o)) return false; }
        else if (x == "-i") { if (!value(i)) return false; }
        else if (x == "-c") { if (!value(c)) return false; }
        else if (x == "--setup") { if (!value(setup)) return false; }
        else if (x == "--json") { if (json) return false; json = true; }
        else if (x == "-b") { if (!value(b)) return false; }
        else if (x == "-R") { if (!value(root)) return false; }
        else if (x == "-D") { bool once = false; if (!value(once)) return false; }
        else if (x.size() > 2 && x.compare(0, 2, "-D") == 0) { /* -Dname=value */ }
        else if (!x.empty() && x[0] != '-') {
            if (file || x.size() <= 5 || x.compare(x.size() - 5, 5, ".lean") != 0) return false;
            file = true;
        } else return false;
    }
    return file;
}

// ---------------------------------------------------------------------------------------------------------------
// Socket helpers

int64_t now_ms() {
    timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return static_cast<int64_t>(ts.tv_sec) * 1000 + ts.tv_nsec / 1000000;
}

// Waits until `fd` is readable or writable; `deadline` is a `now_ms` time, or 0 for none.
bool wait_fd(int fd, short events, int64_t deadline) {
    for (;;) {
        int t = -1;
        if (deadline) {
            int64_t left = deadline - now_ms();
            if (left <= 0) return false;
            t = static_cast<int>(std::min<int64_t>(left, INT_MAX));
        }
        pollfd p{fd, events, 0};
        int r = poll(&p, 1, t);
        if (r > 0) return true;
        if (r == 0) return false;
        if (errno != EINTR) return false;
    }
}

bool send_all(int fd, char const * p, size_t n) {
    int64_t deadline = now_ms() + k_handshake_ms;
    while (n > 0) {
        ssize_t k = send(fd, p, n, MSG_NOSIGNAL);
        if (k < 0) {
            if (errno == EINTR) continue;
            if ((errno == EAGAIN || errno == EWOULDBLOCK) && wait_fd(fd, POLLOUT, deadline)) continue;
            return false;
        }
        p += k; n -= static_cast<size_t>(k);
    }
    return true;
}

bool send_frame(int fd, uint32_t kind, string const & payload) {
    frame_header h{k_magic, kind, static_cast<uint32_t>(payload.size())};
    string m(reinterpret_cast<char const *>(&h), sizeof h);
    m += payload;
    return send_all(fd, m.data(), m.size());
}

// Reads `n` bytes. `deadline` as in `wait_fd`.
bool recv_exact(int fd, char * p, size_t n, int64_t deadline) {
    while (n > 0) {
        ssize_t k = recv(fd, p, n, deadline ? MSG_DONTWAIT : 0);
        if (k > 0) { p += k; n -= static_cast<size_t>(k); continue; }
        if (k == 0) return false;
        if (errno == EINTR) continue;
        if ((errno == EAGAIN || errno == EWOULDBLOCK) && deadline && wait_fd(fd, POLLIN, deadline)) continue;
        return false;
    }
    return true;
}

bool recv_frame(int fd, frame_header & h, string & payload, int64_t deadline) {
    if (!recv_exact(fd, reinterpret_cast<char *>(&h), sizeof h, deadline)) return false;
    if (h.magic != k_magic || h.len > k_max_payload) return false;
    payload.resize(h.len);
    return h.len == 0 || recv_exact(fd, &payload[0], h.len, deadline);
}

struct fd_list {
    vector<int> fd;
    ~fd_list() { clear(); }
    void clear() {
        for (int f : fd) if (f >= 0) close(f);
        fd.clear();
    }
};

// ---------------------------------------------------------------------------------------------------------------
// The client

int g_forward_fd = -1;

void forward_signal(int sig) {
    int saved = errno;
    char m[sizeof(frame_header) + 4];
    frame_header h{k_magic, k_signal, 4};
    uint32_t s = static_cast<uint32_t>(sig);
    memcpy(m, &h, sizeof h);
    memcpy(m + sizeof h, &s, 4);
    ssize_t r = send(g_forward_fd, m, sizeof m, MSG_NOSIGNAL | MSG_DONTWAIT);
    (void)r;
    errno = saved;
}

void write_text_file(string const & path, string const & text) {
    int fd = open(path.c_str(), O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0666);
    if (fd < 0) return;
    ssize_t r = write(fd, text.data(), text.size());
    (void)r;
    close(fd);
}

bool send_request(int fd, string const & payload, vector<int> const & fds) {
    if (fds.empty() || fds.size() > k_max_fds) return false;
    frame_header h{k_magic, k_request, static_cast<uint32_t>(payload.size())};
    string msg(reinterpret_cast<char const *>(&h), sizeof h);
    msg += payload;
    size_t fds_bytes = fds.size() * sizeof(int);
    vector<char> ctl(CMSG_SPACE(fds_bytes), 0);
    iovec iov{const_cast<char *>(msg.data()), msg.size()};
    msghdr m;
    memset(&m, 0, sizeof m);
    m.msg_iov = &iov; m.msg_iovlen = 1; m.msg_control = ctl.data(); m.msg_controllen = ctl.size();
    cmsghdr * c = CMSG_FIRSTHDR(&m);
    c->cmsg_level = SOL_SOCKET; c->cmsg_type = SCM_RIGHTS; c->cmsg_len = CMSG_LEN(fds_bytes);
    memcpy(CMSG_DATA(c), fds.data(), fds_bytes);
    ssize_t k;
    do k = sendmsg(fd, &m, MSG_NOSIGNAL); while (k < 0 && errno == EINTR);
    if (k < 0) return false;
    return send_all(fd, msg.data() + k, msg.size() - static_cast<size_t>(k));
}

string rusage_json(string const & payload_after_status, bool & ok) {
    reader r(payload_after_status);
    int64_t v[7];
    for (auto & x : v) x = static_cast<int64_t>(r.u64());
    ok = r.ok;
    char out[256];
    snprintf(out, sizeof out,
             "{\"utime_s\":%lld.%06lld,\"stime_s\":%lld.%06lld,\"maxrss_kb\":%lld,\"minflt\":%lld,\"majflt\":%lld,\"served\":true}\n",
             static_cast<long long>(v[0]), static_cast<long long>(v[1]), static_cast<long long>(v[2]),
             static_cast<long long>(v[3]), static_cast<long long>(v[4]), static_cast<long long>(v[5]),
             static_cast<long long>(v[6]));
    return out;
}

// Collects all open file descriptors of this process (sorted ascending) before the client socket is created,
// so the server can preserve both 0..2 and any inherited extra descriptors at their exact numbers. Fails closed
// if `/proc/self/fd` cannot be read, any of 0..2 is closed, or more than `k_max_fds` descriptors are open.
bool collect_open_fds(vector<int> & out) {
    out.clear();
    DIR * d = opendir("/proc/self/fd");
    if (!d) return false;
    int dfd = dirfd(d);
    if (dfd < 0) {
        closedir(d);
        return false;
    }
    bool ok = true;
    for (;;) {
        errno = 0;
        dirent * e = readdir(d);
        if (!e) {
            if (errno != 0) ok = false;
            break;
        }
        char const * name = e->d_name;
        if (strcmp(name, ".") == 0 || strcmp(name, "..") == 0) continue;
        char * end = nullptr;
        errno = 0;
        long fd = strtol(name, &end, 10);
        if (errno != 0 || end == name || *end != '\0' || fd < 0 || fd > INT_MAX) {
            ok = false;
            break;
        }
        if (fd == dfd) continue;
        if (out.size() >= k_max_fds) {
            ok = false;
            break;
        }
        out.push_back(static_cast<int>(fd));
    }
    closedir(d);
    if (!ok) return false;
    std::sort(out.begin(), out.end());
    if (out.size() < 3 || out[0] != 0 || out[1] != 1 || out[2] != 2) return false;
    return true;
}

// True once the server has forked and the client has said GO: the compile is then the server's, and `rc` is set.
bool client_attempt(char const * sock, int argc, char ** argv, string const & rusage_file, int & rc) {
    vector<string> av(argv, argv + argc);
    if (!ordinary_compile(av)) return false;
    for (char ** e = environ; e && *e; ++e)
        if (env_unserved(*e)) return false;
    vector<int> open_fds;
    if (!collect_open_fds(open_fds)) return false;
    sockaddr_un addr;
    memset(&addr, 0, sizeof addr);
    if (strlen(sock) >= sizeof addr.sun_path) return false;
    inputs in;
    if (!capture_inputs(in, nullptr)) return false;
    string payload;
    encode_request(payload, av, in, open_fds);
    if (payload.size() > k_max_payload) return false;

    int fd = socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0);
    if (fd < 0) return false;
    timeval tv{k_handshake_ms / 1000, 0};
    setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof tv);
    setsockopt(fd, SOL_SOCKET, SO_SNDTIMEO, &tv, sizeof tv);
    addr.sun_family = AF_UNIX;
    memcpy(addr.sun_path, sock, strlen(sock));
    if (connect(fd, reinterpret_cast<sockaddr *>(&addr), sizeof addr) != 0 || !send_request(fd, payload, open_fds)) {
        close(fd);
        return false;
    }
    frame_header h;
    string reply;
    if (!recv_frame(fd, h, reply, now_ms() + k_handshake_ms) || h.kind != k_forked || reply.size() != 4) {
        close(fd);
        return false;
    }
    // The child waits for this: if it cannot be sent, nothing has run and the compile is ours.
    if (!send_frame(fd, k_go, string())) {
        close(fd);
        return false;
    }

    // Committed. Forward the signals that stop a compile; a signal that is ignored stays ignored.
    g_forward_fd = fd;
    for (int sig : {SIGINT, SIGTERM, SIGHUP, SIGQUIT}) {
        struct sigaction cur, sa;
        if (sigaction(sig, nullptr, &cur) == 0 && cur.sa_handler == SIG_IGN) continue;
        memset(&sa, 0, sizeof sa);
        sa.sa_handler = forward_signal;
        sa.sa_flags = SA_RESTART;
        sigfillset(&sa.sa_mask);
        sigaction(sig, &sa, nullptr);
    }
    timeval none{0, 0};
    setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &none, sizeof none);
    string body;
    for (;;) {
        if (!recv_frame(fd, h, body, 0)) {
            static char const msg[] = "error: the PaperLean lean server was lost while it ran the compile\n";
            ssize_t r = write(2, msg, sizeof msg - 1);
            (void)r;
            if (!rusage_file.empty()) write_text_file(rusage_file, "{\"served\":false}\n");
            rc = 70;
            return true;
        }
        if (h.kind == k_exit && body.size() == 4 + 7 * 8) break;
    }
    int status;
    memcpy(&status, body.data(), 4);
    if (!rusage_file.empty()) {
        bool ok;
        string j = rusage_json(body.substr(4), ok);
        write_text_file(rusage_file, ok ? j : string("{\"served\":true}\n"));
    }
    close(fd);
    if (WIFSIGNALED(status)) {
        // die of the signal the child died of, without a second core dump
        int sig = WTERMSIG(status);
        struct rlimit nocore = {0, 0};
        setrlimit(RLIMIT_CORE, &nocore);
        signal(sig, SIG_DFL);
        sigset_t s;
        sigemptyset(&s);
        sigaddset(&s, sig);
        sigprocmask(SIG_UNBLOCK, &s, nullptr);
        raise(sig);
        _exit(128 + sig);
    }
    rc = WIFEXITED(status) ? WEXITSTATUS(status) : 70;
    return true;
}

// ---------------------------------------------------------------------------------------------------------------
// The server

enum class conn_state { wait_go, run };

struct conn {
    int fd = -1;        // the client's connection, -1 once the client is gone
    pid_t pid = 0;
    int go_w = -1;      // write end of the pipe the child waits on
    conn_state state = conn_state::wait_go;
    int64_t born = 0;   // when the child was forked (a client that does not say GO is dropped)
    string in;
};

struct server {
    string path;
    pid_t pid = 0;
    inputs own;
    struct sigaction orig[k_nsig + 1];
    bool log = false;
    int64_t idle_ms = 600000;
    int stall_ms = 0;
    int listen_fd = -1;
    int pipe_r = -1, pipe_w = -1;
    string tmp_path;
    bool published = false;
    dev_t pub_dev = 0;
    ino_t pub_ino = 0;
    vector<conn> conns;
};

server g;

void log_line(string const & s) {
    if (!g.log) return;
    string m = "paperlean-serve: " + s + "\n";
    ssize_t r = write(2, m.data(), m.size());
    (void)r;
}

void die_msg(string const & s) {
    string m = "lean --paperlean-serve: " + s + "\n";
    ssize_t r = write(2, m.data(), m.size());
    (void)r;
}

void server_cleanup() {
    if (g.pid != getpid()) return; // a forked child runs this too
    if (!g.tmp_path.empty()) unlink(g.tmp_path.c_str());
    if (g.published) {
        struct stat st;
        if (lstat(g.path.c_str(), &st) == 0 && st.st_dev == g.pub_dev && st.st_ino == g.pub_ino) unlink(g.path.c_str());
        g.published = false;
    }
}

void server_signal(int sig) {
    int saved = errno;
    unsigned char b = static_cast<unsigned char>(sig);
    ssize_t r = write(g.pipe_w, &b, 1);
    (void)r;
    errno = saved;
}

int count_threads() {
    DIR * d = opendir("/proc/self/task");
    if (!d) return -1;
    int n = 0;
    for (;;) {
        errno = 0;
        dirent * e = readdir(d);
        if (!e) break;
        if (e->d_name[0] != '.') ++n;
    }
    int rd_err = errno;
    closedir(d);
    if (rd_err != 0) return -1;
    return n;
}

// Whether `path` names a socket that a server is listening on (1), a stale socket that was removed (0), or
// something that must be left alone (-1; `why` says what).
int probe_socket_path(string const & path, string & why) {
    struct stat st;
    if (lstat(path.c_str(), &st) != 0) {
        if (errno == ENOENT) return 0;
        why = "cannot examine " + path + ": " + strerror(errno);
        return -1;
    }
    if (!S_ISSOCK(st.st_mode)) {
        why = path + " exists and is not a socket";
        return -1;
    }
    int fd = socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0);
    if (fd < 0) { why = string("socket: ") + strerror(errno); return -1; }
    sockaddr_un addr;
    memset(&addr, 0, sizeof addr);
    addr.sun_family = AF_UNIX;
    memcpy(addr.sun_path, path.data(), path.size());
    int r, e;
    do r = connect(fd, reinterpret_cast<sockaddr *>(&addr), sizeof addr); while (r != 0 && errno == EINTR);
    e = errno;
    close(fd);
    if (r == 0) { why = "a server is already listening on " + path; return 1; }
    if (e == ECONNREFUSED || e == ENOENT) {
        // stale: remove it, unless it was replaced meanwhile
        struct stat st2;
        if (lstat(path.c_str(), &st2) == 0 && st2.st_dev == st.st_dev && st2.st_ino == st.st_ino) unlink(path.c_str());
        return 0;
    }
    why = path + " cannot be probed: " + strerror(e);
    return -1;
}

// Creates the socket under a temporary name, listens, and publishes it under its name unless that exists.
bool publish_socket(string & why) {
    g.tmp_path = g.path + ".t" + std::to_string(static_cast<long long>(getpid()));
    unlink(g.tmp_path.c_str());
    int fd = socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC | SOCK_NONBLOCK, 0);
    if (fd < 0) { why = string("socket: ") + strerror(errno); return false; }
    sockaddr_un addr;
    memset(&addr, 0, sizeof addr);
    addr.sun_family = AF_UNIX;
    memcpy(addr.sun_path, g.tmp_path.data(), g.tmp_path.size());
    mode_t old = umask(0177);
    int r = ::bind(fd, reinterpret_cast<sockaddr *>(&addr), sizeof addr);
    int e = errno;
    umask(old);
    if (r != 0) { close(fd); g.tmp_path.clear(); why = "cannot bind " + string(addr.sun_path) + ": " + strerror(e); return false; }
    if (chmod(g.tmp_path.c_str(), 0600) != 0 || listen(fd, 128) != 0) {
        why = string("cannot listen: ") + strerror(errno);
        close(fd);
        return false;
    }
    // The name appears only now that the socket listens; a plain `rename` would replace a server that won the race.
    int pr = -1;
    bool no_renameat2 = true;
#ifdef SYS_renameat2
    pr = static_cast<int>(syscall(SYS_renameat2, AT_FDCWD, g.tmp_path.c_str(), AT_FDCWD, g.path.c_str(), RENAME_NOREPLACE));
    no_renameat2 = pr != 0 && (errno == EINVAL || errno == ENOSYS || errno == ENOTSUP);
#endif
    if (no_renameat2) {
        // (a file system without `RENAME_NOREPLACE`: a hard link does not replace an existing name either)
        pr = link(g.tmp_path.c_str(), g.path.c_str());
        if (pr == 0) unlink(g.tmp_path.c_str());
    }
    if (pr != 0) {
        why = errno == EEXIST ? "a server is already listening on " + g.path : "cannot publish " + g.path + ": " + strerror(errno);
        close(fd);
        unlink(g.tmp_path.c_str());
        g.tmp_path.clear();
        return false;
    }
    g.tmp_path.clear();
    struct stat st;
    if (lstat(g.path.c_str(), &st) != 0) { why = "cannot examine " + g.path; close(fd); return false; }
    g.published = true;
    g.pub_dev = st.st_dev;
    g.pub_ino = st.st_ino;
    g.listen_fd = fd;
    return true;
}

// Whether the path still names this server's socket.
bool still_published() {
    struct stat st;
    return lstat(g.path.c_str(), &st) == 0 && st.st_dev == g.pub_dev && st.st_ino == g.pub_ino;
}

// Receives the request frame and the open descriptors that belong to it.
bool recv_request(int fd, string & payload, fd_list & fds, int64_t deadline) {
    frame_header h;
    size_t got = 0;
    while (got < sizeof h) {
        if (!wait_fd(fd, POLLIN, deadline)) return false;
        char ctl[CMSG_SPACE(k_max_fds * sizeof(int))];
        memset(ctl, 0, sizeof ctl);
        iovec iov{reinterpret_cast<char *>(&h) + got, sizeof h - got};
        msghdr m;
        memset(&m, 0, sizeof m);
        m.msg_iov = &iov; m.msg_iovlen = 1; m.msg_control = ctl; m.msg_controllen = sizeof ctl;
        ssize_t k = recvmsg(fd, &m, MSG_CMSG_CLOEXEC | MSG_DONTWAIT);
        if (k < 0) {
            if (errno == EINTR || errno == EAGAIN || errno == EWOULDBLOCK) continue;
            return false;
        }
        bool bad = (m.msg_flags & MSG_CTRUNC) != 0;
        for (cmsghdr * c = CMSG_FIRSTHDR(&m); c; c = CMSG_NXTHDR(&m, c)) {
            if (c->cmsg_level != SOL_SOCKET || c->cmsg_type != SCM_RIGHTS) { bad = true; continue; }
            size_t n = (c->cmsg_len - CMSG_LEN(0)) / sizeof(int);
            for (size_t i = 0; i < n; ++i) {
                int f;
                memcpy(&f, CMSG_DATA(c) + i * sizeof(int), sizeof f);
                if (fds.fd.size() < k_max_fds) fds.fd.push_back(f); else { close(f); bad = true; }
            }
        }
        if (bad || k == 0) return false;
        got += static_cast<size_t>(k);
    }
    if (fds.fd.size() < 3 || h.magic != k_magic || h.kind != k_request || h.len > k_max_payload) return false;
    payload.resize(h.len);
    return h.len == 0 || recv_exact(fd, &payload[0], h.len, deadline);
}

void client_gone(conn & c) {
    if (c.pid > 0) kill(c.pid, SIGKILL);
    if (c.fd >= 0) close(c.fd);
    c.fd = -1;
    if (c.go_w >= 0) close(c.go_w);
    c.go_w = -1;
}

// Handles what a connected client sent after its request: GO and signals. False once the client is gone.
bool service_conn(conn & c) {
    char buf[256];
    for (;;) {
        ssize_t k = recv(c.fd, buf, sizeof buf, MSG_DONTWAIT);
        if (k > 0) { c.in.append(buf, static_cast<size_t>(k)); if (c.in.size() > 4096) { client_gone(c); return false; } continue; }
        if (k == 0) { client_gone(c); return false; }
        if (errno == EINTR) continue;
        if (errno == EAGAIN || errno == EWOULDBLOCK) break;
        client_gone(c);
        return false;
    }
    while (c.in.size() >= sizeof(frame_header)) {
        frame_header h;
        memcpy(&h, c.in.data(), sizeof h);
        if (h.magic != k_magic || h.len > 16) { client_gone(c); return false; }
        if (c.in.size() < sizeof h + h.len) break;
        string pl = c.in.substr(sizeof h, h.len);
        c.in.erase(0, sizeof h + h.len);
        if (h.kind == k_go && c.state == conn_state::wait_go && c.go_w >= 0) {
            char one = 'g';
            ssize_t r;
            do r = write(c.go_w, &one, 1); while (r < 0 && errno == EINTR);
            close(c.go_w);
            c.go_w = -1;
            c.state = conn_state::run;
        } else if (h.kind == k_signal && c.state == conn_state::run && pl.size() == 4) {
            uint32_t s;
            memcpy(&s, pl.data(), 4);
            if (s == SIGINT || s == SIGTERM || s == SIGHUP || s == SIGQUIT) kill(c.pid, static_cast<int>(s));
        } else {
            client_gone(c);
            return false;
        }
    }
    return true;
}

// Reaps the children that ended and tells their clients.
void reap_children() {
    for (;;) {
        int status = 0;
        struct rusage ru;
        pid_t p = wait4(-1, &status, WNOHANG, &ru);
        if (p < 0 && errno == EINTR) continue;
        if (p <= 0) break;
        for (size_t i = 0; i < g.conns.size(); ++i) {
            conn & c = g.conns[i];
            if (c.pid != p) continue;
            if (c.fd >= 0) {
                string body(reinterpret_cast<char const *>(&status), 4);
                put64(body, static_cast<uint64_t>(ru.ru_utime.tv_sec)); put64(body, static_cast<uint64_t>(ru.ru_utime.tv_usec));
                put64(body, static_cast<uint64_t>(ru.ru_stime.tv_sec)); put64(body, static_cast<uint64_t>(ru.ru_stime.tv_usec));
                put64(body, static_cast<uint64_t>(ru.ru_maxrss)); put64(body, static_cast<uint64_t>(ru.ru_minflt));
                put64(body, static_cast<uint64_t>(ru.ru_majflt));
                send_frame(c.fd, k_exit, body);
                log_line("child " + std::to_string(static_cast<long long>(p)) + " ended with status " + std::to_string(status));
            }
            c.pid = 0; // reaped: its number may be reused, so nothing may be sent to it
            client_gone(c);
            g.conns.erase(g.conns.begin() + static_cast<std::ptrdiff_t>(i));
            break;
        }
    }
}

[[noreturn]] void child_fail(string const & what) {
    string m = "lean: PaperLean server child: " + what + "\n";
    ssize_t r = write(2, m.data(), m.size());
    (void)r;
    _exit(70);
}

// In the forked child, after GO: makes the process the client's, as a fresh process is.
void install_request(request_data const & rq, fd_list & fds, request & out) {
    // Close every server descriptor first so only the received client descriptors remain open.
    auto is_received = [&](int f) {
        for (int rf : fds.fd) if (rf == f) return true;
        return false;
    };
    vector<int> to_close;
    DIR * d = opendir("/proc/self/fd");
    if (!d)
        child_fail(string("cannot open /proc/self/fd: ") + strerror(errno));
    int dfd = dirfd(d);
    for (;;) {
        errno = 0;
        dirent * e = readdir(d);
        if (!e) break;
        if (e->d_name[0] == '.') continue;
        int f = atoi(e->d_name);
        if (f != dfd && !is_received(f)) to_close.push_back(f);
    }
    int rd_err = errno;
    closedir(d);
    if (rd_err != 0)
        child_fail(string("cannot read /proc/self/fd: ") + strerror(rd_err));
    for (int f : to_close) close(f);

    // Install every received descriptor at its exact client descriptor number (`rq.fd_nums` is strictly
    // increasing and begins with 0, 1, 2), using at most one scratch descriptor to break any overlap.
    size_t k = fds.fd.size();
    for (size_t i = 0; i < k; ++i) {
        int want = static_cast<int>(rq.fd_nums[i]);
        if (fds.fd[i] == want) {
            if (fcntl(want, F_SETFD, 0) < 0)
                child_fail(string("cannot clear CLOEXEC on descriptor ") + std::to_string(want) + ": " + strerror(errno));
            continue;
        }
        for (size_t j = i + 1; j < k; ++j) {
            if (fds.fd[j] == want) {
                int moved = fcntl(fds.fd[j], F_DUPFD_CLOEXEC, 3);
                if (moved < 0)
                    child_fail(string("cannot move descriptor ") + std::to_string(want) + ": " + strerror(errno));
                close(fds.fd[j]);
                fds.fd[j] = moved;
                break;
            }
        }
        if (dup2(fds.fd[i], want) < 0)
            child_fail(string("cannot install descriptor ") + std::to_string(want) + ": " + strerror(errno));
        close(fds.fd[i]);
        fds.fd[i] = want;
    }
    // Ownership of the installed descriptors now belongs to the child process.
    fds.fd.clear();
    // The signals the server handled itself get the disposition the client has (the server's inherited one).
    for (int sig : {SIGCHLD, SIGTERM, SIGINT, SIGHUP})
        sigaction(sig, &g.orig[sig], nullptr);
    for (auto const & r : rq.in.rlimits) {
        struct rlimit cur;
        auto res = static_cast<decltype(RLIMIT_CPU)>(r.resource);
        if (getrlimit(res, &cur) != 0) continue;
        if (cur.rlim_cur == static_cast<rlim_t>(r.cur) && cur.rlim_max == static_cast<rlim_t>(r.max)) continue;
        struct rlimit want;
        want.rlim_cur = static_cast<rlim_t>(r.cur);
        want.rlim_max = static_cast<rlim_t>(r.max);
        if (setrlimit(res, &want) != 0) child_fail(string("cannot install resource limit ") + std::to_string(r.resource));
    }
    umask(static_cast<mode_t>(rq.in.umask_bits));
    if (chdir(rq.in.cwd.c_str()) != 0) child_fail("cannot change to " + rq.in.cwd + ": " + strerror(errno));
    // The environment is the client's entries in the client's order (`getenv` finds the first of a repeated name).
    char ** env = static_cast<char **>(calloc(rq.in.env.size() + 1, sizeof(char *)));
    if (!env) child_fail("out of memory");
    for (size_t i = 0; i < rq.in.env.size(); ++i) env[i] = strdup(rq.in.env[i].c_str());
    environ = env;
    out.argc = static_cast<int>(rq.argv.size());
    out.argv = static_cast<char **>(calloc(rq.argv.size() + 1, sizeof(char *)));
    if (!out.argv) child_fail("out of memory");
    for (size_t i = 0; i < rq.argv.size(); ++i) out.argv[i] = strdup(rq.argv[i].c_str());
    sigset_t mask;
    sigemptyset(&mask);
    for (int s = 1; s <= k_nsig; ++s)
        if (rq.in.blocked & (uint64_t(1) << (s - 1))) sigaddset(&mask, s);
    sigprocmask(SIG_SETMASK, &mask, nullptr);
}

// Handles one connection to the listening socket. True in the forked child (`out` is set then).
bool handle_accept(request & out) {
    int fd = accept4(g.listen_fd, nullptr, nullptr, SOCK_CLOEXEC | SOCK_NONBLOCK);
    if (fd < 0) return false;
    struct ucred cred;
    socklen_t cl = sizeof cred;
    if (getsockopt(fd, SOL_SOCKET, SO_PEERCRED, &cred, &cl) != 0 || cred.uid != geteuid()) { close(fd); return false; }
    fd_list fds;
    string payload;
    request_data rq;
    if (!recv_request(fd, payload, fds, now_ms() + k_handshake_ms) || !decode_request(payload, rq) ||
        fds.fd.size() != rq.fd_nums.size()) {
        log_line("refused request: it is malformed or incomplete");
        send_frame(fd, k_refused, "malformed request");
        close(fd);
        return false;
    }
    string why;
    if (!ordinary_compile(rq.argv)) why = "the command line is not an ordinary compile";
    for (auto const & e : rq.in.env)
        if (why.empty() && env_unserved(e)) why = "profile or timing output is not served";
    if (why.empty()) why = differs(g.own, rq.in);
    if (why.empty()) {
        vector<uint8_t> cur_affinity;
        if (!capture_affinity(cur_affinity)) why = "cannot verify CPU affinity";
        else if (cur_affinity != rq.in.affinity) why = "the CPU affinity differs";
    }
    if (why.empty()) {
        struct rlimit nofile;
        if (getrlimit(RLIMIT_NOFILE, &nofile) == 0 && nofile.rlim_cur != RLIM_INFINITY) {
            if (fds.fd.size() + 1 > static_cast<size_t>(nofile.rlim_cur))
                why = "too many open descriptors for RLIMIT_NOFILE";
            for (uint32_t fn : rq.fd_nums)
                if (why.empty() && static_cast<rlim_t>(fn) >= nofile.rlim_cur)
                    why = "descriptor number exceeds RLIMIT_NOFILE";
        }
    }
    if (why.empty() && count_threads() != 1) why = "the server has more than one thread";
    if (!why.empty()) {
        log_line("refused request: " + why);
        send_frame(fd, k_refused, why);
        close(fd);
        return false;
    }
    if (g.stall_ms > 0) usleep(static_cast<useconds_t>(g.stall_ms) * 1000);
    // (a client that has given up is not served)
    char peek;
    ssize_t pk = recv(fd, &peek, 1, MSG_PEEK | MSG_DONTWAIT);
    if (pk == 0 || (pk < 0 && errno != EAGAIN && errno != EWOULDBLOCK && errno != EINTR)) { close(fd); return false; }

    int go[2];
    if (pipe2(go, O_CLOEXEC) != 0) {
        log_line(string("refused request: pipe: ") + strerror(errno));
        send_frame(fd, k_refused, "the server has no descriptors left");
        close(fd);
        return false;
    }
    // (no signal may reach the child before it has restored its signal state)
    sigset_t all, old;
    sigfillset(&all);
    sigprocmask(SIG_SETMASK, &all, &old);
    fflush(nullptr);
    pid_t pid = fork();
    if (pid < 0) {
        int e = errno;
        sigprocmask(SIG_SETMASK, &old, nullptr);
        close(go[0]); close(go[1]);
        log_line(string("refused request: fork: ") + strerror(e));
        send_frame(fd, k_refused, "the server cannot fork");
        close(fd);
        return false;
    }
    if (pid == 0) {
        prctl(PR_SET_PDEATHSIG, SIGKILL);
        if (getppid() != g.pid) _exit(70);
        close(go[1]);
        char one;
        ssize_t r;
        do r = read(go[0], &one, 1); while (r < 0 && errno == EINTR);
        close(go[0]);
        if (r != 1) _exit(70); // the server or the client is gone: the compile does not run
        install_request(rq, fds, out);
        return true;
    }
    sigprocmask(SIG_SETMASK, &old, nullptr);
    close(go[0]);
    conn c;
    c.fd = fd; c.pid = pid; c.go_w = go[1]; c.born = now_ms();
    string body(4, '\0');
    uint32_t p32 = static_cast<uint32_t>(pid);
    memcpy(&body[0], &p32, 4);
    g.conns.push_back(c);
    log_line("forked child " + std::to_string(static_cast<long long>(pid)) + " for " + (rq.argv.size() > 1 ? rq.argv[1] : string()));
    if (!send_frame(fd, k_forked, body)) client_gone(g.conns.back());
    return false;
}

bool env_int(char const * name, int64_t & v) {
    char const * s = getenv(name);
    if (!s || !*s) return false;
    char * end = nullptr;
    long long x = strtoll(s, &end, 10);
    if (*end != '\0') return false;
    v = x;
    return true;
}

} // namespace

// ---------------------------------------------------------------------------------------------------------------

bool client_try(int argc, char ** argv, int & rc) {
    char const * sock = getenv("PAPERLEAN_LEAN_SERVER");
    if (!sock || !*sock) return false;
    char const * ru = getenv("PAPERLEAN_LEAN_SERVER_RUSAGE");
    string rusage_file = ru ? ru : "";
    if (client_attempt(sock, argc, argv, rusage_file, rc)) return true;
    if (!rusage_file.empty()) write_text_file(rusage_file, "{\"served\":false}\n");
    return false;
}

bool server_requested(int argc, char ** argv) {
    return argc == 3 && strcmp(argv[1], "--paperlean-serve") == 0;
}

int server_prepare(int, char ** argv) {
    // The server's descriptors 0, 1 and 2 are its own business (a request brings the client's): if one is closed,
    // it becomes /dev/null, so that no descriptor of the server gets that number and the log cannot reach it.
    for (int i = 0; i < 3; ++i)
        if (fcntl(i, F_GETFD) < 0) {
            int f = open("/dev/null", O_RDWR);
            if (f > 2) close(f);
        }
    g.path = argv[2];
    g.pid = getpid();
    if (g.path.empty() || g.path.size() + 14 > sizeof(sockaddr_un::sun_path)) {
        die_msg("the socket path is empty or too long");
        return 1;
    }
    int64_t v;
    g.log = getenv("PAPERLEAN_SERVE_LOG") != nullptr;
    if (env_int("PAPERLEAN_SERVE_IDLE_S", v) && v > 0 && v < (INT64_MAX / 1000)) g.idle_ms = v * 1000;
    if (env_int("PAPERLEAN_SERVE_TEST_STALL_BEFORE_FORK_MS", v) && v > 0 && v <= 60000) g.stall_ms = static_cast<int>(v);
    string why;
    if (probe_socket_path(g.path, why) != 0) {
        die_msg(why);
        return 1;
    }
    if (!capture_inputs(g.own, g.orig)) {
        die_msg("cannot examine the process");
        return 1;
    }
    int p[2];
    if (pipe2(p, O_CLOEXEC | O_NONBLOCK) != 0) {
        die_msg(string("pipe: ") + strerror(errno));
        return 1;
    }
    g.pipe_r = p[0];
    g.pipe_w = p[1];
    atexit(server_cleanup);
    // A signal that arrives during initialization is handled when serving starts (a signal that was ignored
    // when the server started stays ignored, except SIGCHLD, which the server needs).
    for (int sig : {SIGCHLD, SIGTERM, SIGINT, SIGHUP}) {
        if (sig != SIGCHLD && g.orig[sig].sa_handler == SIG_IGN && !(g.orig[sig].sa_flags & SA_SIGINFO)) continue;
        struct sigaction sa;
        memset(&sa, 0, sizeof sa);
        sa.sa_handler = server_signal;
        sa.sa_flags = SA_RESTART | (sig == SIGCHLD ? SA_NOCLDSTOP : 0);
        sigfillset(&sa.sa_mask);
        sigaction(sig, &sa, nullptr);
    }
    return -1;
}

int server_run(request & out) {
    int n = count_threads();
    if (n != 1) {
        die_msg("cannot serve: the process has " + std::to_string(n) + " threads after initialization, not 1");
        return 70;
    }
    {
        // (a stop signal that came during initialization: nothing was published, so nothing is left)
        unsigned char b[64];
        ssize_t k;
        while ((k = read(g.pipe_r, b, sizeof b)) > 0)
            for (ssize_t i = 0; i < k; ++i)
                if (b[i] == SIGTERM || b[i] == SIGINT || b[i] == SIGHUP) return 0;
    }
    string why;
    if (!publish_socket(why)) {
        die_msg(why);
        return 1;
    }
    log_line("listening on " + g.path);
    int64_t last_activity = now_ms();
    int64_t last_check = last_activity;
    bool draining = false;
    int rc = 0;
    for (;;) {
        vector<pollfd> pfds;
        pfds.push_back({g.listen_fd, POLLIN, 0});
        pfds.push_back({g.pipe_r, POLLIN, 0});
        for (auto const & c : g.conns) pfds.push_back({c.fd, POLLIN, 0});
        int pr = poll(pfds.data(), pfds.size(), 1000);
        if (pr < 0 && errno != EINTR) { die_msg(string("poll: ") + strerror(errno)); rc = 1; draining = true; }

        bool stop = false;
        if (pr > 0 && (pfds[1].revents & POLLIN)) {
            unsigned char b[64];
            ssize_t k;
            while ((k = read(g.pipe_r, b, sizeof b)) > 0)
                for (ssize_t i = 0; i < k; ++i)
                    if (b[i] == SIGTERM || b[i] == SIGINT || b[i] == SIGHUP) stop = true;
        }
        reap_children();
        if (pr > 0) {
            // (`pfds` is in the order of `conns` as it was; the loop only follows descriptors, so it is
            // safe that the connections are changed by `reap_children`)
            for (size_t i = 2; i < pfds.size(); ++i) {
                if (!(pfds[i].revents & (POLLIN | POLLHUP | POLLERR)) || pfds[i].fd < 0) continue;
                for (auto & c : g.conns)
                    if (c.fd == pfds[i].fd) { service_conn(c); break; }
            }
        }
        if (stop && !draining) {
            log_line("stopping");
            draining = true;
        }
        if (!draining && pr > 0 && (pfds[0].revents & POLLIN)) {
            for (int i = 0; i < 64; ++i) {
                if (handle_accept(out)) return -1; // the child
                last_activity = now_ms();
                if (poll(&pfds[0], 1, 0) <= 0 || !(pfds[0].revents & POLLIN)) break;
            }
        }
        int64_t now = now_ms();
        for (auto & c : g.conns)
            if (c.fd >= 0 && c.state == conn_state::wait_go && now - c.born > 2 * k_handshake_ms) {
                log_line("a client did not say GO");
                client_gone(c);
            }
        if (!draining && now - last_check >= 1000) {
            last_check = now;
            if (!still_published()) {
                log_line("the socket was removed or replaced");
                g.published = false; // not ours any more: do not remove it
                draining = true;
            }
        }
        if (!draining && g.conns.empty() && now - last_activity >= g.idle_ms) {
            log_line("idle timeout");
            draining = true;
        }
        if (draining) {
            // no new clients; the children that run are waited for
            if (g.listen_fd >= 0) {
                close(g.listen_fd);
                g.listen_fd = -1;
                server_cleanup();
            }
            if (g.conns.empty()) return rc;
        }
        if (!g.conns.empty()) last_activity = now;
    }
}

} // namespace paperlean_server
} // namespace lean

#else // not Linux: no server; `lean` runs as before

namespace lean {
namespace paperlean_server {
bool client_try(int, char **, int &) { return false; }
bool server_requested(int, char **) { return false; }
int server_prepare(int, char **) { return 1; }
int server_run(request &) { return 1; }
} // namespace paperlean_server
} // namespace lean

#endif
