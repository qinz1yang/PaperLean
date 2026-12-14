/*
Copyright (c) 2026 PaperLean contributors.
Released under Apache 2.0 license as described in the file LICENSE.
*/
#include <algorithm>
#include <atomic>
#include <cerrno>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <mutex>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>
#include <lean/lean.h>
#include "runtime/alloc.h"

#if !defined(LEAN_WINDOWS)
#include <dirent.h>
#include <fcntl.h>
#include <signal.h>
#include <sys/stat.h>
#include <unistd.h>
extern "C" { extern char **environ; }
#endif

#if defined(__linux__) && defined(__x86_64__)
#include <elf.h>
#include <linux/audit.h>
#include <linux/filter.h>
#include <linux/seccomp.h>
#include <sys/prctl.h>
#include <sys/ptrace.h>
#include <sys/syscall.h>
#include <sys/uio.h>
#include <sys/user.h>
#include <sys/wait.h>
#endif

namespace lean {
namespace paperlean {
namespace {

struct hb_entry {
    std::string name;
    uint32_t line;
    uint32_t col;
    uint32_t end_line;
    uint32_t end_col;
    uint64_t start;
    uint64_t stop;
    uint64_t max_hb;
};

struct hb_state {
    std::atomic<bool> initialized{false};
#if !defined(LEAN_WINDOWS)
    std::atomic<pid_t> pid{0};
#endif
    bool enabled = false;
    bool optional = false;
    std::string out_file;
    std::string trace_key;
    std::mutex mutex;
    std::vector<hb_entry> entries;
};

void init_hb_state(hb_state & st) {
    st.enabled = false;
    st.optional = false;
    st.out_file.clear();
    st.trace_key.clear();
    st.entries.clear();
    if (char const * p = std::getenv("PAPERLEAN_HEARTBEATS_FILE")) {
        if (*p != '\0') {
            st.enabled = true;
            st.out_file = p;
            if (char const * k = std::getenv("PAPERLEAN_HEARTBEATS_KEY")) {
                st.trace_key = k;
            }
            if (char const * opt = std::getenv("PAPERLEAN_HEARTBEATS_OPTIONAL")) {
                st.optional = (std::strcmp(opt, "1") == 0);
            }
        }
    }
#if !defined(LEAN_WINDOWS)
    st.pid.store(getpid(), std::memory_order_relaxed);
#endif
    st.initialized.store(true, std::memory_order_release);
}

hb_state & get_hb_state() {
    static hb_state * s = new hb_state();
#if !defined(LEAN_WINDOWS)
    pid_t cur = getpid();
    if (!s->initialized.load(std::memory_order_acquire) ||
        s->pid.load(std::memory_order_relaxed) != cur) {
        std::lock_guard<std::mutex> lk(s->mutex);
        if (!s->initialized.load(std::memory_order_relaxed) ||
            s->pid.load(std::memory_order_relaxed) != cur) {
            init_hb_state(*s);
        }
    }
#else
    if (!s->initialized.load(std::memory_order_acquire)) {
        std::lock_guard<std::mutex> lk(s->mutex);
        if (!s->initialized.load(std::memory_order_relaxed)) {
            init_hb_state(*s);
        }
    }
#endif
    return *s;
}

std::atomic<uint64_t> g_hb_tmp_gen{0};

void json_escape(std::ostringstream & os, std::string const & s) {
    os << '"';
    for (unsigned char c : s) {
        switch (c) {
            case '"':  os << "\\\""; break;
            case '\\': os << "\\\\"; break;
            case '\b': os << "\\b";  break;
            case '\f': os << "\\f";  break;
            case '\n': os << "\\n";  break;
            case '\r': os << "\\r";  break;
            case '\t': os << "\\t";  break;
            default:
                if (c < 0x20) {
                    char buf[8];
                    std::snprintf(buf, sizeof(buf), "\\u%04x", static_cast<unsigned>(c));
                    os << buf;
                } else {
                    os << static_cast<char>(c);
                }
                break;
        }
    }
    os << '"';
}

#if !defined(LEAN_WINDOWS)
bool ensure_parent_dirs(std::string const & file, int & out_errno) {
    auto slash = file.find_last_of('/');
    if (slash == std::string::npos || slash == 0) return true;
    std::string dir = file.substr(0, slash);
    size_t pos = 1;
    while (pos <= dir.size()) {
        size_t next = dir.find('/', pos);
        std::string sub = (next == std::string::npos) ? dir : dir.substr(0, next);
        if (!sub.empty()) {
            if (mkdir(sub.c_str(), 0777) != 0 && errno != EEXIST) {
                int mk_err = errno;
                struct stat st;
                if (stat(sub.c_str(), &st) != 0 || !S_ISDIR(st.st_mode)) {
                    out_errno = mk_err;
                    return false;
                }
            }
        }
        if (next == std::string::npos) break;
        pos = next + 1;
    }
    return true;
}

std::string get_host_tag() {
    char buf[256];
    buf[0] = '\0';
    if (gethostname(buf, sizeof(buf) - 1) != 0 || buf[0] == '\0') {
        return "host";
    }
    buf[sizeof(buf) - 1] = '\0';
    std::string out;
    out.reserve(std::strlen(buf));
    for (char const * p = buf; *p != '\0'; ++p) {
        unsigned char c = static_cast<unsigned char>(*p);
        if ((c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') ||
            c == '.' || c == '_' || c == '-') {
            out.push_back(static_cast<char>(c));
        } else {
            out.push_back('_');
        }
    }
    return out.empty() ? std::string("host") : out;
}

std::string random_hex() {
    uint64_t val = 0;
    int rfd = open("/dev/urandom", O_RDONLY | O_CLOEXEC);
    bool got = false;
    if (rfd >= 0) {
        ssize_t n = read(rfd, &val, sizeof(val));
        close(rfd);
        got = (n == static_cast<ssize_t>(sizeof(val)));
    }
    if (!got) {
        auto now = static_cast<uint64_t>(
            std::chrono::steady_clock::now().time_since_epoch().count());
        uint64_t seq = g_hb_tmp_gen.fetch_add(1, std::memory_order_relaxed) + 1;
        val = now ^ (static_cast<uint64_t>(getpid()) << 32) ^ (seq * 0x9e3779b97f4a7c15ULL);
    }
    char hex[17];
    std::snprintf(hex, sizeof(hex), "%016llx", static_cast<unsigned long long>(val));
    return std::string(hex);
}
#endif

lean_obj_res mk_hb_io_error(std::string const & msg) {
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg.c_str())));
}

} // namespace

extern "C" LEAN_EXPORT uint8_t lean_paperlean_heartbeats_enabled() {
    return get_hb_state().enabled ? 1 : 0;
}

extern "C" LEAN_EXPORT lean_obj_res lean_paperlean_heartbeats_record(
    b_lean_obj_arg name, uint32_t line, uint32_t col, uint32_t end_line, uint32_t end_col,
    uint64_t start, uint64_t stop, uint64_t max_hb) {
    hb_state & st = get_hb_state();
    if (st.enabled) {
        std::lock_guard<std::mutex> lock(st.mutex);
        st.entries.push_back({ lean_string_cstr(name), line, col, end_line, end_col, start, stop, max_hb });
    }
    // Restore the thread heartbeat counter to `stop` so label/position extraction and recording
    // never add heartbeats to any surrounding command or tactic budget.
    lean::set_heartbeats(stop);
    return lean_box(0);
}

extern "C" LEAN_EXPORT lean_obj_res lean_paperlean_heartbeats_write(
    b_lean_obj_arg mod_name, b_lean_obj_arg version, b_lean_obj_arg build, b_lean_obj_arg githash) {
    hb_state & st = get_hb_state();
    if (!st.enabled) return lean_io_result_mk_ok(lean_box(0));
    std::vector<hb_entry> snapshot;
    {
        std::lock_guard<std::mutex> lock(st.mutex);
        snapshot = st.entries;
    }
    std::ostringstream os;
    os << "{\"format\":1,\"module\":";
    json_escape(os, lean_string_cstr(mod_name));
    os << ",\"traceHash\":";
    json_escape(os, st.trace_key);
    os << ",\"paperlean\":";
    json_escape(os, lean_string_cstr(version));
    os << ",\"build\":";
    json_escape(os, lean_string_cstr(build));
    os << ",\"githash\":";
    json_escape(os, lean_string_cstr(githash));
    os << ",\"decls\":[";
    for (size_t i = 0; i < snapshot.size(); ++i) {
        if (i > 0) os << ',';
        auto const & e = snapshot[i];
        uint64_t used = e.stop >= e.start ? (e.stop - e.start) : 0;
        os << "{\"name\":";
        json_escape(os, e.name);
        os << ",\"line\":" << e.line
           << ",\"col\":" << e.col
           << ",\"endLine\":" << e.end_line
           << ",\"endCol\":" << e.end_col
           << ",\"start\":" << e.start
           << ",\"end\":" << e.stop
           << ",\"used\":" << used
           << ",\"max\":" << e.max_hb << "}";
    }
    os << "]}\n";
    std::string payload = os.str();

    auto fail_or_warn = [&](std::string const & msg) -> lean_obj_res {
        if (!st.optional) return mk_hb_io_error(msg);
#if !defined(LEAN_WINDOWS)
        // Best-effort removal of any stale same-key record so a failed optional write cannot leave
        // behind an outdated record for the same trace key.
        (void)unlink(st.out_file.c_str());
#else
        (void)std::remove(st.out_file.c_str());
#endif
        std::fprintf(stderr, "warning: paperlean: %s (continuing without heartbeat record)\n", msg.c_str());
        return lean_io_result_mk_ok(lean_box(0));
    };

#if !defined(LEAN_WINDOWS)
    int dir_err = 0;
    if (!ensure_parent_dirs(st.out_file, dir_err)) {
        return fail_or_warn("failed to create heartbeat record directory for '" + st.out_file +
                            "': " + std::strerror(dir_err));
    }
    std::string host = get_host_tag();
    unsigned long pid = static_cast<unsigned long>(getpid());
    uint64_t gen = g_hb_tmp_gen.fetch_add(1, std::memory_order_relaxed) + 1;
    std::string base_tmp = st.out_file + ".tmp." + host + "-" + std::to_string(pid) + "-" + std::to_string(gen);
    std::string tmp;
    int fd = -1;
    int open_err = 0;
    constexpr int kMaxAttempts = 64;
    for (int attempt = 0; attempt < kMaxAttempts; ++attempt) {
        tmp = (attempt == 0)
            ? base_tmp
            : (base_tmp + "-" + std::to_string(attempt) + "-" + random_hex());
        fd = open(tmp.c_str(), O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC, 0666);
        if (fd >= 0) break;
        open_err = errno;
        if (open_err != EEXIST) break;
    }
    if (fd < 0) {
        return fail_or_warn("failed to create temporary heartbeat record for '" + st.out_file +
                            "': " + std::strerror(open_err));
    }
    char const * ptr = payload.data();
    size_t rem = payload.size();
    bool write_ok = true;
    int io_err = 0;
    while (rem > 0) {
        ssize_t w = write(fd, ptr, rem);
        if (w < 0) {
            if (errno == EINTR) continue;
            io_err = errno;
            write_ok = false;
            break;
        }
        ptr += w;
        rem -= static_cast<size_t>(w);
    }
    if (close(fd) != 0) {
        if (write_ok) io_err = errno;
        write_ok = false;
    }
    if (!write_ok) {
        unlink(tmp.c_str());
        return fail_or_warn("failed to write heartbeat record '" + st.out_file +
                            "': " + std::strerror(io_err));
    }
    if (rename(tmp.c_str(), st.out_file.c_str()) != 0) {
        int ren_err = errno;
        unlink(tmp.c_str());
        return fail_or_warn("failed to publish heartbeat record '" + st.out_file +
                            "': " + std::strerror(ren_err));
    }
#else
    FILE * f = std::fopen(st.out_file.c_str(), "wb");
    if (!f) {
        int err = errno;
        return fail_or_warn("failed to open heartbeat record '" + st.out_file +
                            "': " + std::strerror(err));
    }
    bool ok = (std::fwrite(payload.data(), 1, payload.size(), f) == payload.size());
    int err = ok ? 0 : errno;
    if (std::fclose(f) != 0 && ok) {
        ok = false;
        err = errno;
    }
    if (!ok) {
        return fail_or_warn("failed to write heartbeat record '" + st.out_file +
                            "': " + std::strerror(err));
    }
#endif
    return lean_io_result_mk_ok(lean_box(0));
}

namespace {

// Fast 4-lane 256-bit streaming content hash (~10 GB/s) for fingerprinting official-recheck inputs.
// Reads every byte of every file; produces a 64-hex-char 256-bit digest with independent lanes.
struct fast_hash256_ctx {
    uint64_t h0, h1, h2, h3;
    uint64_t total_len;
    uint8_t buf[32];
    size_t buflen;

    static inline uint64_t load64(uint8_t const * p) {
        uint64_t v;
        std::memcpy(&v, p, 8);
        return v;
    }

    static inline uint64_t mix64(uint64_t a, uint64_t b) {
#if defined(__SIZEOF_INT128__)
        __uint128_t r = static_cast<__uint128_t>(a) * static_cast<__uint128_t>(b);
        return static_cast<uint64_t>(r) ^ static_cast<uint64_t>(r >> 64);
#else
        uint64_t x = (a ^ (a >> 30)) * 0xbf58476d1ce4e5b9ull;
        x = (x ^ (x >> 27)) * 0x94d049bb133111ebull;
        return x ^ (x >> 31) ^ b;
#endif
    }

    void init() {
        h0 = 0x243f6a8885a308d3ull;
        h1 = 0x13198a2e03707344ull;
        h2 = 0xa4093822299f31d0ull;
        h3 = 0x082efa98ec4e6c89ull;
        total_len = 0;
        buflen = 0;
    }

    inline void step32(uint8_t const * p) {
        h0 = mix64(h0 ^ load64(p),      0x9e3779b185ebca87ull);
        h1 = mix64(h1 ^ load64(p + 8),  0xc2b2ae3d27d4eb4full);
        h2 = mix64(h2 ^ load64(p + 16), 0x165667b19e3779f9ull);
        h3 = mix64(h3 ^ load64(p + 24), 0x85ebca77c2b2ae63ull);
    }

    void update(void const * data, size_t len) {
        auto const * p = static_cast<uint8_t const *>(data);
        total_len += len;
        if (buflen > 0) {
            size_t take = std::min(len, 32 - buflen);
            std::memcpy(buf + buflen, p, take);
            buflen += take;
            p += take;
            len -= take;
            if (buflen == 32) {
                step32(buf);
                buflen = 0;
            }
        }
        while (len >= 32) {
            step32(p);
            p += 32;
            len -= 32;
        }
        if (len > 0) {
            std::memcpy(buf, p, len);
            buflen = len;
        }
    }

    std::string final_hex() {
        uint8_t tail[32] = {};
        if (buflen > 0) std::memcpy(tail, buf, buflen);
        tail[buflen] = 0x80;
        step32(tail);
        uint64_t l0 = mix64(h0 ^ total_len, 0x94d049bb133111ebull);
        uint64_t l1 = mix64(h1 ^ l0,        0xbf58476d1ce4e5b9ull);
        uint64_t l2 = mix64(h2 ^ l1,        0x9e3779b185ebca87ull);
        uint64_t l3 = mix64(h3 ^ l2,        0xc2b2ae3d27d4eb4full);
        l0 = mix64(l0 ^ l3, 0x165667b19e3779f9ull);
        l1 = mix64(l1 ^ l0, 0x85ebca77c2b2ae63ull);
        l2 = mix64(l2 ^ l1, 0x27d4eb2f165667c5ull);
        l3 = mix64(l3 ^ l2, 0x94d049bb133111ebull);
        uint64_t lanes[4] = {l0, l1, l2, l3};
        static constexpr char hex[] = "0123456789abcdef";
        std::string out(64, '0');
        for (int i = 0; i < 4; ++i) {
            for (int j = 0; j < 16; ++j) {
                out[i * 16 + j] = hex[(lanes[i] >> ((15 - j) * 4)) & 0xfu];
            }
        }
        return out;
    }
};

using sha256_ctx = fast_hash256_ctx;

bool sha256_file_fd(int fd, std::string & out_hex) {
    sha256_ctx ctx;
    ctx.init();
    uint8_t buf[65536];
    for (;;) {
        ssize_t n = read(fd, buf, sizeof(buf));
        if (n < 0) {
            if (errno == EINTR) continue;
            return false;
        }
        if (n == 0) break;
        ctx.update(buf, static_cast<size_t>(n));
    }
    out_hex = ctx.final_hex();
    return true;
}

bool sha256_regular_file(std::string const & path, std::string & out_hex) {
#if !defined(LEAN_WINDOWS)
    int fd = open(path.c_str(), O_RDONLY | O_CLOEXEC);
    if (fd < 0) return false;
    struct stat st{};
    bool ok = (fstat(fd, &st) == 0 && S_ISREG(st.st_mode) && sha256_file_fd(fd, out_hex));
    close(fd);
    return ok;
#else
    FILE * f = std::fopen(path.c_str(), "rb");
    if (!f) return false;
    sha256_ctx ctx;
    ctx.init();
    uint8_t buf[65536];
    for (;;) {
        size_t n = std::fread(buf, 1, sizeof(buf), f);
        if (n > 0) ctx.update(buf, n);
        if (n < sizeof(buf)) {
            if (std::ferror(f)) { std::fclose(f); return false; }
            break;
        }
    }
    std::fclose(f);
    out_hex = ctx.final_hex();
    return true;
#endif
}

struct path_snapshot {
    bool ok = false;
    std::string kind;
    std::string hash;
    std::string link_target;
    std::string meta;
};

#if !defined(LEAN_WINDOWS)
std::string format_stat_meta(struct stat const & st) {
    char buf[160];
#if defined(__APPLE__)
    long long m_s = static_cast<long long>(st.st_mtimespec.tv_sec);
    long long m_ns = static_cast<long long>(st.st_mtimespec.tv_nsec);
    long long c_s = static_cast<long long>(st.st_ctimespec.tv_sec);
    long long c_ns = static_cast<long long>(st.st_ctimespec.tv_nsec);
#else
    long long m_s = static_cast<long long>(st.st_mtim.tv_sec);
    long long m_ns = static_cast<long long>(st.st_mtim.tv_nsec);
    long long c_s = static_cast<long long>(st.st_ctim.tv_sec);
    long long c_ns = static_cast<long long>(st.st_ctim.tv_nsec);
#endif
    std::snprintf(buf, sizeof(buf), "%llu:%llu:%u:%llu:%u:%u:%lld:%lld.%09lld:%lld.%09lld",
                  static_cast<unsigned long long>(st.st_dev),
                  static_cast<unsigned long long>(st.st_ino),
                  static_cast<unsigned>(st.st_mode),
                  static_cast<unsigned long long>(st.st_nlink),
                  static_cast<unsigned>(st.st_uid),
                  static_cast<unsigned>(st.st_gid),
                  static_cast<long long>(st.st_size),
                  m_s, m_ns, c_s, c_ns);
    return std::string(buf);
}

std::string clean_slashes_common(std::string const & p) {
    std::string out;
    out.reserve(p.size());
    bool prev_slash = false;
    for (char c : p) {
        if (c == '/') {
            if (!prev_slash) out.push_back('/');
            prev_slash = true;
        } else {
            out.push_back(c);
            prev_slash = false;
        }
    }
    while (out.size() > 1 && out.back() == '/') out.pop_back();
    return out;
}

// Directories whose mtime/ctime change solely because Lake/official-heartbeats writes report or
// verdict files during a build: `ws_dir`, its ancestor directories, `ws_dir/.lake`, and
// `ws_dir/.lake/paperlean-heartbeats.paperlean`. Regular files and all other directories always
// bind full stat metadata.
bool is_ws_ancestor_or_lake(std::string const & path_raw, std::string const & ws_dir_raw) {
    if (ws_dir_raw.empty()) return false;
    std::string p = clean_slashes_common(path_raw);
    std::string ws = clean_slashes_common(ws_dir_raw);
    if (p == ws || p == ws + "/.lake" || p == ws + "/.lake/paperlean-heartbeats.paperlean") {
        return true;
    }
    if (p == "/") return true;
    return ws.size() > p.size() && ws.compare(0, p.size(), p) == 0 && ws[p.size()] == '/';
}

bool readlink_full(std::string const & path, std::string & out) {
    size_t cap = 512;
    while (cap <= 65536) {
        std::string buf(cap, '\0');
        ssize_t n = readlink(path.c_str(), buf.data(), cap);
        if (n < 0) return false;
        if (static_cast<size_t>(n) < cap) {
            buf.resize(static_cast<size_t>(n));
            out = std::move(buf);
            return true;
        }
        cap *= 2;
    }
    return false;
}

bool hash_dir_entries(std::string const & path, std::string & out_hex) {
    DIR * d = opendir(path.c_str());
    if (!d) return false;
    std::vector<std::string> names;
    for (;;) {
        errno = 0;
        struct dirent * ent = readdir(d);
        if (!ent) {
            if (errno != 0) { closedir(d); return false; }
            break;
        }
        if (std::strcmp(ent->d_name, ".") == 0 || std::strcmp(ent->d_name, "..") == 0) continue;
        names.emplace_back(ent->d_name);
    }
    closedir(d);
    std::sort(names.begin(), names.end());
    sha256_ctx ctx;
    ctx.init();
    for (auto const & nm : names) {
        ctx.update(nm.data(), nm.size());
        char nul = '\0';
        ctx.update(&nul, 1);
    }
    out_hex = ctx.final_hex();
    return true;
}

path_snapshot snapshot_path_uncached(std::string const & path, bool list_dir, bool skip_dir_meta = false) {
    path_snapshot snap;
    struct stat lst{};
    if (lstat(path.c_str(), &lst) != 0) {
        if (errno == ENOENT || errno == ENOTDIR) {
            snap.ok = true;
            snap.kind = "absent";
            return snap;
        }
        return snap;
    }
    struct stat st{};
    std::string link_meta_suffix;
    if (S_ISLNK(lst.st_mode)) {
        if (!readlink_full(path, snap.link_target)) return snap;
        link_meta_suffix = "|L:" + format_stat_meta(lst);
        if (stat(path.c_str(), &st) != 0) {
            if (errno == ENOENT || errno == ENOTDIR) {
                snap.ok = true;
                snap.kind = "absent";
                snap.meta = link_meta_suffix;
                return snap;
            }
            return snap;
        }
    } else {
        st = lst;
    }
    if (S_ISREG(st.st_mode)) {
        std::string m0 = format_stat_meta(st);
        int fd = open(path.c_str(), O_RDONLY | O_CLOEXEC);
        if (fd < 0) return snap;
        struct stat fst1{}, fst2{};
        bool ok = (fstat(fd, &fst1) == 0 && S_ISREG(fst1.st_mode) &&
                   format_stat_meta(fst1) == m0 &&
                   sha256_file_fd(fd, snap.hash) &&
                   fstat(fd, &fst2) == 0 && format_stat_meta(fst2) == m0);
        close(fd);
        if (!ok) return snap;
        snap.ok = true;
        snap.kind = "file";
        snap.meta = m0 + link_meta_suffix;
        return snap;
    }
    if (S_ISDIR(st.st_mode)) {
        if (list_dir) {
            std::string m0 = format_stat_meta(st);
            if (!hash_dir_entries(path, snap.hash)) return snap;
            struct stat st2{};
            if (stat(path.c_str(), &st2) != 0 || format_stat_meta(st2) != m0) return snap;
            snap.ok = true;
            snap.kind = "dir";
            snap.meta = m0 + link_meta_suffix;
            return snap;
        }
        snap.ok = true;
        snap.kind = "stat_dir";
        snap.meta = (skip_dir_meta ? std::string() : format_stat_meta(st)) + link_meta_suffix;
        return snap;
    }
    return snap;
}

// Fast live metadata check without re-hashing file contents: used to verify cached pre-snapshots
// or repeated accesses of the same path during a single traced run.
bool quick_meta_matches(std::string const & path, path_snapshot const & expected, bool skip_dir_meta) {
    struct stat lst{};
    if (lstat(path.c_str(), &lst) != 0) {
        if (errno == ENOENT || errno == ENOTDIR) {
            return expected.kind == "absent" && expected.link_target.empty() && expected.meta.empty();
        }
        return false;
    }
    struct stat st{};
    std::string link_target;
    std::string link_meta_suffix;
    if (S_ISLNK(lst.st_mode)) {
        if (!readlink_full(path, link_target) || link_target != expected.link_target) return false;
        link_meta_suffix = "|L:" + format_stat_meta(lst);
        if (stat(path.c_str(), &st) != 0) {
            if (errno == ENOENT || errno == ENOTDIR) {
                return expected.kind == "absent" && expected.meta == link_meta_suffix;
            }
            return false;
        }
    } else {
        if (!expected.link_target.empty()) return false;
        st = lst;
    }
    if (S_ISREG(st.st_mode)) {
        return expected.kind == "file" && (format_stat_meta(st) + link_meta_suffix) == expected.meta;
    }
    if (S_ISDIR(st.st_mode)) {
        if (expected.kind == "dir") {
            return (format_stat_meta(st) + link_meta_suffix) == expected.meta;
        }
        if (expected.kind == "stat_dir") {
            std::string cur_meta = (skip_dir_meta ? std::string() : format_stat_meta(st)) + link_meta_suffix;
            return cur_meta == expected.meta;
        }
        return false;
    }
    return false;
}

struct snap_cache_state {
    std::mutex mu;
    uint64_t gen = 0;
    std::unordered_map<std::string, path_snapshot> entries;
};

snap_cache_state & get_snap_cache() {
    static snap_cache_state * c = new snap_cache_state();
    return *c;
}

path_snapshot snapshot_path_cached(std::string const & path, bool list_dir, uint64_t snap_gen,
                                   bool skip_dir_meta = false) {
    if (snap_gen == 0) {
        return snapshot_path_uncached(path, list_dir, skip_dir_meta);
    }
    std::string key = std::string(list_dir ? "D" : (skip_dir_meta ? "A" : "S")) + ":" + path;
    auto & cache = get_snap_cache();
    {
        std::lock_guard<std::mutex> lk(cache.mu);
        if (cache.gen == snap_gen) {
            auto it = cache.entries.find(key);
            if (it != cache.entries.end()) return it->second;
        } else {
            cache.gen = snap_gen;
            cache.entries.clear();
        }
    }
    path_snapshot snap = snapshot_path_uncached(path, list_dir, skip_dir_meta);
    {
        std::lock_guard<std::mutex> lk(cache.mu);
        if (cache.gen == snap_gen) {
            cache.entries.emplace(std::move(key), snap);
        }
    }
    return snap;
}

// Captures a zero-interference pre-read metadata snapshot at syscall entry (`lstat` + `stat` +
// `readlink` ONLY — no `open`/`close`, so it never triggers `IN_OPEN`/`IN_CLOSE_NOWRITE` or
// perturbs the traced process or watchers). Querying `stat` also arms kernel multigrain
// `ctime`/`mtime` tracking so any subsequent write before exit advances `meta`.
path_snapshot capture_pre_meta(std::string const & path, bool list_dir, bool skip_dir_meta) {
    path_snapshot snap;
    struct stat lst{};
    if (lstat(path.c_str(), &lst) != 0) {
        if (errno == ENOENT || errno == ENOTDIR) {
            snap.ok = true;
            snap.kind = "absent";
            return snap;
        }
        return snap;
    }
    struct stat st{};
    std::string link_meta_suffix;
    if (S_ISLNK(lst.st_mode)) {
        if (!readlink_full(path, snap.link_target)) return snap;
        link_meta_suffix = "|L:" + format_stat_meta(lst);
        if (stat(path.c_str(), &st) != 0) {
            if (errno == ENOENT || errno == ENOTDIR) {
                snap.ok = true;
                snap.kind = "absent";
                snap.meta = link_meta_suffix;
                return snap;
            }
            return snap;
        }
    } else {
        st = lst;
    }
    if (S_ISREG(st.st_mode)) {
        snap.ok = true;
        snap.kind = "file";
        snap.meta = format_stat_meta(st) + link_meta_suffix;
        return snap;
    }
    if (S_ISDIR(st.st_mode)) {
        snap.ok = true;
        if (list_dir) {
            snap.kind = "dir";
            snap.meta = format_stat_meta(st) + link_meta_suffix;
        } else {
            snap.kind = "stat_dir";
            snap.meta = (skip_dir_meta ? std::string() : format_stat_meta(st)) + link_meta_suffix;
        }
        return snap;
    }
    return snap;
}

// Post-exit snapshot for a traced official check: verifies fresh post-exit `lstat`+`stat`
// metadata matches the pre-read `pre` snapshot captured at syscall entry, then reuses the
// in-process `snap_gen` digest ONLY when `kind`, `link_target`, and `meta` match identically;
// otherwise reads and hashes fresh with `fstat_before == fstat_after`.
path_snapshot snapshot_path_verified_post(std::string const & path, bool list_dir, bool skip_dir_meta,
                                          path_snapshot const & pre, uint64_t snap_gen) {
    path_snapshot post_meta = capture_pre_meta(path, list_dir, skip_dir_meta);
    if (!post_meta.ok || post_meta.kind != pre.kind ||
        post_meta.link_target != pre.link_target || post_meta.meta != pre.meta) {
        return path_snapshot{};
    }
    if (post_meta.kind != "file" && post_meta.kind != "dir") {
        return post_meta;
    }
    std::string key = std::string(post_meta.kind == "dir" ? "D:" : "S:") + path;
    if (snap_gen != 0) {
        auto & cache = get_snap_cache();
        std::lock_guard<std::mutex> lk(cache.mu);
        if (cache.gen == snap_gen) {
            auto it = cache.entries.find(key);
            if (it != cache.entries.end() && it->second.ok &&
                it->second.kind == post_meta.kind &&
                it->second.link_target == post_meta.link_target &&
                it->second.meta == post_meta.meta) {
                return it->second;
            }
        } else {
            cache.gen = snap_gen;
            cache.entries.clear();
        }
    }
    path_snapshot snap = snapshot_path_uncached(path, list_dir, skip_dir_meta);
    if (!snap.ok || snap.kind != pre.kind ||
        snap.link_target != pre.link_target || snap.meta != pre.meta) {
        return path_snapshot{};
    }
    if (snap_gen != 0) {
        auto & cache = get_snap_cache();
        std::lock_guard<std::mutex> lk(cache.mu);
        if (cache.gen == snap_gen) {
            cache.entries[std::move(key)] = snap;
        }
    }
    return snap;
}

std::map<std::string, std::string> build_effective_env_map(b_lean_obj_arg env_overrides_obj) {
    std::map<std::string, std::string> env_map;
    if (environ) {
        for (char ** p = environ; *p; ++p) {
            char const * eq = std::strchr(*p, '=');
            if (eq) {
                env_map[std::string(*p, static_cast<size_t>(eq - *p))] = std::string(eq + 1);
            }
        }
    }
    size_t nenv = lean_array_size(env_overrides_obj);
    for (size_t i = 0; i < nenv; ++i) {
        b_lean_obj_arg kv = lean_array_get_core(env_overrides_obj, i);
        b_lean_obj_arg k_obj = lean_ctor_get(kv, 0);
        b_lean_obj_arg v_opt = lean_ctor_get(kv, 1);
        std::string k(lean_string_cstr(k_obj), lean_string_size(k_obj) - 1);
        if (lean_is_scalar(v_opt)) {
            env_map.erase(k);
        } else {
            b_lean_obj_arg v_obj = lean_ctor_get(v_opt, 0);
            env_map[k] = std::string(lean_string_cstr(v_obj), lean_string_size(v_obj) - 1);
        }
    }
    return env_map;
}
#endif

static inline lean_obj_res mk_pair(lean_obj_arg a, lean_obj_arg b) {
    lean_obj_res p = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p, 0, a);
    lean_ctor_set(p, 1, b);
    return p;
}

static inline lean_obj_res mk_some(lean_obj_arg v) {
    lean_obj_res o = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(o, 0, v);
    return o;
}

static inline lean_obj_res mk_lean_str(std::string const & s) {
    return lean_mk_string_from_bytes(s.data(), s.size());
}

#if defined(__linux__) && defined(__x86_64__)
bool read_child_bytes(pid_t tid, uint64_t addr, void * dst, size_t len) {
    if (addr == 0) return false;
    struct iovec local_iov{dst, len};
    struct iovec remote_iov{reinterpret_cast<void *>(addr), len};
    ssize_t n = process_vm_readv(tid, &local_iov, 1, &remote_iov, 1, 0);
    if (n == static_cast<ssize_t>(len)) return true;
    auto * out = static_cast<uint8_t *>(dst);
    size_t done = 0;
    while (done < len) {
        errno = 0;
        long w = ptrace(PTRACE_PEEKDATA, tid, reinterpret_cast<void *>(addr + done), 0);
        if (w == -1 && errno != 0) return false;
        size_t take = std::min(sizeof(long), len - done);
        std::memcpy(out + done, &w, take);
        done += take;
    }
    return true;
}

bool read_child_str(pid_t tid, uint64_t addr, std::string & out) {
    out.clear();
    if (addr == 0) return false;
    char buf[256];
    while (out.size() < 4096) {
        size_t chunk = std::min(sizeof(buf), 4096 - out.size());
        struct iovec local_iov{buf, chunk};
        struct iovec remote_iov{reinterpret_cast<void *>(addr + out.size()), chunk};
        ssize_t n = process_vm_readv(tid, &local_iov, 1, &remote_iov, 1, 0);
        if (n <= 0) {
            errno = 0;
            long w = ptrace(PTRACE_PEEKDATA, tid, reinterpret_cast<void *>(addr + out.size()), 0);
            if (w == -1 && errno != 0) return false;
            char const * p = reinterpret_cast<char const *>(&w);
            for (size_t i = 0; i < sizeof(long); ++i) {
                if (p[i] == '\0') return true;
                out.push_back(p[i]);
            }
            continue;
        }
        for (ssize_t i = 0; i < n; ++i) {
            if (buf[i] == '\0') return true;
            out.push_back(buf[i]);
        }
    }
    return false;
}

std::string clean_slashes(std::string const & p) {
    std::string out;
    out.reserve(p.size());
    bool prev_slash = false;
    for (char c : p) {
        if (c == '/') {
            if (!prev_slash) out.push_back('/');
            prev_slash = true;
        } else {
            out.push_back(c);
            prev_slash = false;
        }
    }
    while (out.size() > 1 && out.back() == '/') out.pop_back();
    return out;
}

bool resolve_child_path(pid_t tid, int dirfd, std::string const & rel, std::string & out) {
    if (!rel.empty() && rel[0] == '/') {
        out = clean_slashes(rel);
        return true;
    }
    char linkpath[128];
    if (dirfd == AT_FDCWD) {
        std::snprintf(linkpath, sizeof(linkpath), "/proc/%d/cwd", tid);
    } else if (dirfd >= 0) {
        std::snprintf(linkpath, sizeof(linkpath), "/proc/%d/fd/%d", tid, dirfd);
    } else {
        return false;
    }
    std::string base;
    if (!readlink_full(linkpath, base) || base.empty() || base[0] != '/') return false;
    if (rel.empty()) {
        out = clean_slashes(base);
    } else {
        out = clean_slashes(base + "/" + rel);
    }
    return true;
}

bool has_dotdot_component(std::string const & p) {
    size_t i = 0;
    while (i < p.size()) {
        while (i < p.size() && p[i] == '/') ++i;
        size_t j = i;
        while (j < p.size() && p[j] != '/') ++j;
        if (j - i == 2 && p[i] == '.' && p[i + 1] == '.') return true;
        i = j;
    }
    return false;
}

bool is_inside_tmpdir(std::string const & p, std::string const & tmp_dir) {
    if (tmp_dir.empty() || has_dotdot_component(p)) return false;
    if (p == tmp_dir) return true;
    return p.size() > tmp_dir.size() &&
           p.compare(0, tmp_dir.size(), tmp_dir) == 0 &&
           p[tmp_dir.size()] == '/';
}

bool starts_with(std::string const & s, char const * pfx) {
    size_t n = std::strlen(pfx);
    return s.size() >= n && s.compare(0, n, pfx) == 0;
}

bool is_allowed_proc_leaf(std::string const & leaf) {
    return leaf == "exe" || leaf == "statm" || leaf == "status" || leaf == "maps" ||
           leaf == "cgroup" || leaf == "mountinfo" || leaf == "limits" || leaf == "cmdline";
}

// Classifies virtual kernel paths: returns 1 if safe runtime virtual path (ignore),
// -1 if untrackable virtual path (must fail closed), 0 if normal filesystem path (record).
int classify_virtual_path(std::string const & p, std::set<pid_t> const & seen_tids) {
    if (p == "/dev/shm" || starts_with(p, "/dev/shm/")) return 0;
    if (p == "/dev" || p == "/dev/null" || p == "/dev/zero" || p == "/dev/urandom" ||
        p == "/dev/random" || p == "/dev/tty") {
        return 1;
    }
    if (starts_with(p, "/dev/")) return -1;
    if (p == "/proc" || starts_with(p, "/proc/")) {
        if (p == "/proc/sys/vm/overcommit_memory" || p == "/proc/version_signature" ||
            p == "/proc/cpuinfo" || p == "/proc/meminfo" || p == "/proc/stat" ||
            p == "/proc/filesystems") {
            return 1;
        }
        if (starts_with(p, "/proc/self/")) {
            return is_allowed_proc_leaf(p.substr(11)) ? 1 : -1;
        }
        if (starts_with(p, "/proc/thread-self/")) {
            return is_allowed_proc_leaf(p.substr(18)) ? 1 : -1;
        }
        // Check /proc/<traced_tid>/<allowed_leaf>
        size_t slash = p.find('/', 6);
        if (slash != std::string::npos) {
            std::string pid_str = p.substr(6, slash - 6);
            char * endp = nullptr;
            long v = std::strtol(pid_str.c_str(), &endp, 10);
            if (endp && *endp == '\0' && v > 0 && seen_tids.count(static_cast<pid_t>(v))) {
                return is_allowed_proc_leaf(p.substr(slash + 1)) ? 1 : -1;
            }
        }
        return -1;
    }
    if (p == "/sys" || starts_with(p, "/sys/")) {
        if (p == "/sys/devices/system/cpu" || starts_with(p, "/sys/devices/system/cpu/") ||
            p == "/sys/devices/system/node" || starts_with(p, "/sys/devices/system/node/") ||
            p == "/sys/fs/cgroup" || starts_with(p, "/sys/fs/cgroup/") ||
            p == "/sys/kernel/mm/transparent_hugepage" ||
            starts_with(p, "/sys/kernel/mm/transparent_hugepage/")) {
            return 1;
        }
        return -1;
    }
    return 0;
}
#endif

} // namespace

extern "C" LEAN_EXPORT lean_obj_res lean_paperlean_hash_file(
        b_lean_obj_arg path_obj, uint64_t snap_gen, lean_obj_arg) {
    std::string path(lean_string_cstr(path_obj), lean_string_size(path_obj) - 1);
#if !defined(LEAN_WINDOWS)
    path_snapshot snap = snapshot_path_cached(path, false, snap_gen);
    if (!snap.ok || snap.kind != "file") {
        return lean_io_result_mk_ok(lean_box(0));
    }
    return lean_io_result_mk_ok(mk_some(mk_lean_str(snap.hash)));
#else
    (void)snap_gen;
    std::string hex;
    if (!sha256_regular_file(path, hex)) {
        return lean_io_result_mk_ok(lean_box(0));
    }
    return lean_io_result_mk_ok(mk_some(mk_lean_str(hex)));
#endif
}

extern "C" LEAN_EXPORT lean_obj_res lean_paperlean_prefetch_file_hashes(
        b_lean_obj_arg paths_obj, uint64_t snap_gen, lean_obj_arg) {
#if defined(LEAN_WINDOWS)
    (void)paths_obj; (void)snap_gen;
    return lean_io_result_mk_ok(lean_box(0));
#else
    if (snap_gen == 0) return lean_io_result_mk_ok(lean_box(0));
    size_t n = lean_array_size(paths_obj);
    if (n == 0) return lean_io_result_mk_ok(lean_box(0));
    std::vector<std::string> paths;
    paths.reserve(n);
    for (size_t i = 0; i < n; ++i) {
        b_lean_obj_arg s = lean_array_get_core(paths_obj, i);
        paths.emplace_back(lean_string_cstr(s), lean_string_size(s) - 1);
    }
    std::sort(paths.begin(), paths.end());
    paths.erase(std::unique(paths.begin(), paths.end()), paths.end());

    // Filter out paths already cached for this snap_gen.
    std::vector<std::string> todo;
    {
        auto & cache = get_snap_cache();
        std::lock_guard<std::mutex> lk(cache.mu);
        if (cache.gen != snap_gen) {
            cache.gen = snap_gen;
            cache.entries.clear();
        }
        for (auto const & p : paths) {
            if (cache.entries.find("S:" + p) == cache.entries.end()) {
                todo.push_back(p);
            }
        }
    }
    if (todo.empty()) return lean_io_result_mk_ok(lean_box(0));

    unsigned hw = std::thread::hardware_concurrency();
    size_t nthreads = std::min<size_t>(std::min<size_t>(hw ? hw : 4, 16), todo.size());
    std::vector<path_snapshot> snaps(todo.size());
    if (nthreads <= 1 || todo.size() < 16) {
        for (size_t i = 0; i < todo.size(); ++i) {
            snaps[i] = snapshot_path_uncached(todo[i], false);
        }
    } else {
        std::atomic<size_t> next_idx{0};
        std::vector<std::thread> workers;
        workers.reserve(nthreads);
        for (size_t t = 0; t < nthreads; ++t) {
            workers.emplace_back([&]() {
                for (;;) {
                    size_t i = next_idx.fetch_add(1, std::memory_order_relaxed);
                    if (i >= todo.size()) break;
                    snaps[i] = snapshot_path_uncached(todo[i], false);
                }
            });
        }
        for (auto & w : workers) w.join();
    }
    {
        auto & cache = get_snap_cache();
        std::lock_guard<std::mutex> lk(cache.mu);
        if (cache.gen == snap_gen) {
            for (size_t i = 0; i < todo.size(); ++i) {
                cache.entries.emplace("S:" + todo[i], std::move(snaps[i]));
            }
        }
    }
    return lean_io_result_mk_ok(lean_box(0));
#endif
}

extern "C" LEAN_EXPORT lean_obj_res lean_paperlean_effective_env_hash(
        b_lean_obj_arg env_overrides_obj, lean_obj_arg) {
#if defined(LEAN_WINDOWS)
    (void)env_overrides_obj;
    return lean_io_result_mk_ok(mk_lean_str(""));
#else
    auto env_map = build_effective_env_map(env_overrides_obj);
    fast_hash256_ctx ctx;
    ctx.init();
    char nul = '\0';
    for (auto const & kv : env_map) {
        ctx.update(kv.first.data(), kv.first.size());
        ctx.update(&nul, 1);
        ctx.update(kv.second.data(), kv.second.size());
        ctx.update(&nul, 1);
    }
    return lean_io_result_mk_ok(mk_lean_str(ctx.final_hex()));
#endif
}

extern "C" LEAN_EXPORT lean_obj_res lean_paperlean_validate_observed_inputs(
        b_lean_obj_arg arr_obj, b_lean_obj_arg ws_dir_obj, uint64_t snap_gen, lean_obj_arg) {
#if defined(LEAN_WINDOWS)
    (void)arr_obj;
    (void)ws_dir_obj;
    (void)snap_gen;
    return lean_io_result_mk_ok(lean_box(0));
#else
    size_t n = lean_array_size(arr_obj);
    if (n == 0) return lean_io_result_mk_ok(lean_box(1));
    std::string ws_dir(lean_string_cstr(ws_dir_obj), lean_string_size(ws_dir_obj) - 1);
    struct item_req {
        std::string path, kind, hash, link_target, meta;
    };
    std::vector<item_req> items;
    items.reserve(n);
    for (size_t i = 0; i < n; ++i) {
        b_lean_obj_arg item = lean_array_get_core(arr_obj, i);
        b_lean_obj_arg p_obj = lean_ctor_get(item, 0);
        b_lean_obj_arg r1 = lean_ctor_get(item, 1);
        b_lean_obj_arg k_obj = lean_ctor_get(r1, 0);
        b_lean_obj_arg r2 = lean_ctor_get(r1, 1);
        b_lean_obj_arg h_obj = lean_ctor_get(r2, 0);
        b_lean_obj_arg r3 = lean_ctor_get(r2, 1);
        b_lean_obj_arg l_obj = lean_ctor_get(r3, 0);
        b_lean_obj_arg m_obj = lean_ctor_get(r3, 1);
        items.push_back(item_req{
            std::string(lean_string_cstr(p_obj), lean_string_size(p_obj) - 1),
            std::string(lean_string_cstr(k_obj), lean_string_size(k_obj) - 1),
            std::string(lean_string_cstr(h_obj), lean_string_size(h_obj) - 1),
            std::string(lean_string_cstr(l_obj), lean_string_size(l_obj) - 1),
            std::string(lean_string_cstr(m_obj), lean_string_size(m_obj) - 1)
        });
    }
    unsigned hw = std::thread::hardware_concurrency();
    size_t nthreads = std::min<size_t>(std::min<size_t>(hw ? hw : 4, 16), n);
    std::atomic<bool> all_ok{true};
    auto check_one = [&](item_req const & it) -> bool {
        bool list_dir = (it.kind == "dir");
        bool skip_dir_meta = is_ws_ancestor_or_lake(it.path, ws_dir);
        path_snapshot cur = snapshot_path_cached(it.path, list_dir, snap_gen, skip_dir_meta);
        return cur.ok && cur.kind == it.kind && cur.hash == it.hash &&
               cur.link_target == it.link_target && cur.meta == it.meta;
    };
    if (nthreads <= 1 || n < 32) {
        for (size_t i = 0; i < n; ++i) {
            if (!check_one(items[i])) {
                all_ok.store(false, std::memory_order_relaxed);
                break;
            }
        }
    } else {
        std::atomic<size_t> next_idx{0};
        std::vector<std::thread> workers;
        workers.reserve(nthreads);
        for (size_t t = 0; t < nthreads; ++t) {
            workers.emplace_back([&]() {
                for (;;) {
                    if (!all_ok.load(std::memory_order_relaxed)) break;
                    size_t i = next_idx.fetch_add(1, std::memory_order_relaxed);
                    if (i >= n) break;
                    if (!check_one(items[i])) {
                        all_ok.store(false, std::memory_order_relaxed);
                        break;
                    }
                }
            });
        }
        for (auto & w : workers) w.join();
    }
    return lean_io_result_mk_ok(lean_box(all_ok.load(std::memory_order_relaxed) ? 1 : 0));
#endif
}

extern "C" LEAN_EXPORT lean_obj_res lean_paperlean_run_traced_official(
        b_lean_obj_arg cmd_obj,
        b_lean_obj_arg args_obj,
        b_lean_obj_arg cwd_obj,
        b_lean_obj_arg env_overrides_obj,
        b_lean_obj_arg tmp_dir_obj,
        b_lean_obj_arg stdout_file_obj,
        b_lean_obj_arg stderr_file_obj,
        uint64_t snap_gen,
        lean_obj_arg) {
#if !defined(__linux__) || !defined(__x86_64__)
    (void)cmd_obj; (void)args_obj; (void)cwd_obj; (void)env_overrides_obj;
    (void)tmp_dir_obj; (void)stdout_file_obj; (void)stderr_file_obj; (void)snap_gen;
    return lean_io_result_mk_ok(lean_box(0));
#else
    std::string cmd(lean_string_cstr(cmd_obj), lean_string_size(cmd_obj) - 1);
    std::string cwd(lean_string_cstr(cwd_obj), lean_string_size(cwd_obj) - 1);
    std::string tmp_dir = clean_slashes(std::string(lean_string_cstr(tmp_dir_obj), lean_string_size(tmp_dir_obj) - 1));
    std::string stdout_file(lean_string_cstr(stdout_file_obj), lean_string_size(stdout_file_obj) - 1);
    std::string stderr_file(lean_string_cstr(stderr_file_obj), lean_string_size(stderr_file_obj) - 1);

    std::vector<std::string> arg_strs;
    arg_strs.push_back(cmd);
    size_t nargs = lean_array_size(args_obj);
    for (size_t i = 0; i < nargs; ++i) {
        b_lean_obj_arg a = lean_array_get_core(args_obj, i);
        arg_strs.emplace_back(lean_string_cstr(a), lean_string_size(a) - 1);
    }
    std::vector<char *> argv;
    argv.reserve(arg_strs.size() + 1);
    for (auto & s : arg_strs) argv.push_back(s.data());
    argv.push_back(nullptr);

    auto env_map = build_effective_env_map(env_overrides_obj);
    std::vector<std::string> env_strs;
    env_strs.reserve(env_map.size());
    for (auto const & kv : env_map) {
        env_strs.push_back(kv.first + "=" + kv.second);
    }
    std::vector<char *> envp;
    envp.reserve(env_strs.size() + 1);
    for (auto & s : env_strs) envp.push_back(s.data());
    envp.push_back(nullptr);

    // Build seccomp-bpf filter trapping path-taking, exec, network, and mutation syscalls.
    std::vector<struct sock_filter> filter;
    auto push_bpf = [&](uint16_t code, uint8_t jt, uint8_t jf, uint32_t k) {
        filter.push_back(sock_filter{code, jt, jf, k});
    };
    push_bpf(BPF_LD | BPF_W | BPF_ABS, 0, 0, offsetof(struct seccomp_data, arch));
    push_bpf(BPF_JMP | BPF_JEQ | BPF_K, 1, 0, AUDIT_ARCH_X86_64);
    push_bpf(BPF_RET | BPF_K, 0, 0, SECCOMP_RET_TRACE);
    push_bpf(BPF_LD | BPF_W | BPF_ABS, 0, 0, offsetof(struct seccomp_data, nr));
    uint32_t const traced[] = {
        SYS_open, SYS_openat, SYS_creat,
#ifdef SYS_openat2
        SYS_openat2,
#endif
        SYS_stat, SYS_lstat, SYS_newfstatat,
#ifdef SYS_statx
        SYS_statx,
#endif
        SYS_access, SYS_faccessat,
#ifdef SYS_faccessat2
        SYS_faccessat2,
#endif
        SYS_readlink, SYS_readlinkat,
        SYS_execve,
#ifdef SYS_execveat
        SYS_execveat,
#endif
        SYS_socket, SYS_connect,
#ifdef SYS_io_uring_setup
        SYS_io_uring_setup,
#endif
        SYS_unlink, SYS_unlinkat, SYS_rename, SYS_renameat,
#ifdef SYS_renameat2
        SYS_renameat2,
#endif
        SYS_mkdir, SYS_mkdirat, SYS_rmdir,
        SYS_symlink, SYS_symlinkat, SYS_link, SYS_linkat,
        SYS_chmod, SYS_fchmodat, SYS_truncate
    };
    size_t const ntr = sizeof(traced) / sizeof(traced[0]);
    for (size_t i = 0; i < ntr; ++i) {
        uint8_t jump = static_cast<uint8_t>(ntr - i);
        push_bpf(BPF_JMP | BPF_JEQ | BPF_K, jump, 0, traced[i]);
    }
    push_bpf(BPF_RET | BPF_K, 0, 0, SECCOMP_RET_ALLOW);
    push_bpf(BPF_RET | BPF_K, 0, 0, SECCOMP_RET_TRACE);
    struct sock_fprog prog{static_cast<unsigned short>(filter.size()), filter.data()};

    int devnull = open("/dev/null", O_RDONLY | O_CLOEXEC);
    int out_fd = open(stdout_file.c_str(), O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0600);
    int err_fd = open(stderr_file.c_str(), O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0600);
    if (devnull < 0 || out_fd < 0 || err_fd < 0) {
        if (devnull >= 0) close(devnull);
        if (out_fd >= 0) close(out_fd);
        if (err_fd >= 0) close(err_fd);
        return lean_io_result_mk_ok(lean_box(0));
    }

    constexpr int kSentinelPtrace = 120;
    constexpr int kSentinelNoNewPrivs = 121;
    constexpr int kSentinelSeccomp = 122;

    pid_t root = fork();
    if (root < 0) {
        close(devnull); close(out_fd); close(err_fd);
        return lean_io_result_mk_ok(lean_box(0));
    }
    if (root == 0) {
        if (dup2(devnull, STDIN_FILENO) < 0) _exit(126);
        if (dup2(out_fd, STDOUT_FILENO) < 0) _exit(126);
        if (dup2(err_fd, STDERR_FILENO) < 0) _exit(126);
        if (!cwd.empty() && chdir(cwd.c_str()) != 0) _exit(126);
        if (ptrace(PTRACE_TRACEME, 0, 0, 0) != 0) _exit(kSentinelPtrace);
        if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0) _exit(kSentinelNoNewPrivs);
        if (prctl(PR_SET_SECCOMP, SECCOMP_MODE_FILTER, &prog) != 0) _exit(kSentinelSeccomp);
        raise(SIGSTOP);
        execve(cmd.c_str(), argv.data(), envp.data());
        _exit(127);
    }
    close(devnull);
    close(out_fd);
    close(err_fd);

    int status = 0;
    while (waitpid(root, &status, 0) < 0) {
        if (errno != EINTR) {
            kill(root, SIGKILL);
            waitpid(root, nullptr, 0);
            return lean_io_result_mk_ok(lean_box(0));
        }
    }
    if (!WIFSTOPPED(status)) {
        // Child exited before initial SIGSTOP (e.g. ptrace or seccomp disabled in container).
        return lean_io_result_mk_ok(lean_box(0));
    }
    unsigned long opts = PTRACE_O_TRACESECCOMP | PTRACE_O_TRACECLONE | PTRACE_O_TRACEEXEC |
                         PTRACE_O_TRACEFORK | PTRACE_O_TRACEVFORK | PTRACE_O_EXITKILL;
    if (ptrace(PTRACE_SETOPTIONS, root, 0, opts) != 0) {
        ptrace(PTRACE_DETACH, root, 0, 0);
        kill(root, SIGKILL);
        waitpid(root, nullptr, 0);
        return lean_io_result_mk_ok(lean_box(0));
    }
    ptrace(PTRACE_CONT, root, 0, 0);

    std::set<pid_t> alive{root};
    std::set<pid_t> seen_tids{root};
    std::set<pid_t> started_tids{root};
    std::set<pid_t> exited_tids;
    struct observed_entry {
        bool list_dir = false;
        bool skip_dir_meta = false;
        path_snapshot pre;
    };
    std::map<std::string, observed_entry> observed_paths;
    bool complete = true;
    bool saw_initial_exec = false;
    bool exec_succeeded = false;
    uint32_t root_exit = 1;
    bool root_exited = false;

    auto record_read_path = [&](std::string const & full, bool is_open_call) {
        if (is_inside_tmpdir(full, tmp_dir)) return;
        int vc = classify_virtual_path(full, seen_tids);
        if (vc == 1) return;
        if (vc < 0) { complete = false; return; }
        bool skip_dir_meta = is_ws_ancestor_or_lake(full, cwd);
        auto it = observed_paths.find(full);
        if (it == observed_paths.end()) {
            path_snapshot pre = capture_pre_meta(full, is_open_call, skip_dir_meta);
            if (!pre.ok) { complete = false; return; }
            observed_paths.emplace(full, observed_entry{is_open_call, skip_dir_meta, std::move(pre)});
        } else if (is_open_call && !it->second.list_dir) {
            path_snapshot pre = capture_pre_meta(full, true, skip_dir_meta);
            if (!pre.ok) { complete = false; return; }
            if (it->second.pre.kind != pre.kind &&
                !(it->second.pre.kind == "stat_dir" && pre.kind == "dir")) {
                complete = false;
                return;
            }
            if (it->second.pre.kind == "file" &&
                (it->second.pre.meta != pre.meta || it->second.pre.link_target != pre.link_target)) {
                complete = false;
                return;
            }
            it->second.list_dir = true;
            it->second.pre = std::move(pre);
        } else {
            // Subsequent access during the same run: verify path hasn't mutated mid-run.
            if (!quick_meta_matches(full, it->second.pre, it->second.skip_dir_meta)) {
                complete = false;
            }
        }
    };

    auto check_mutation_path = [&](pid_t tid, int dirfd, uint64_t addr) {
        std::string rel, full;
        if (!read_child_str(tid, addr, rel) || rel.empty() || !resolve_child_path(tid, dirfd, rel, full)) {
            complete = false;
            return;
        }
        if (!is_inside_tmpdir(full, tmp_dir)) {
            complete = false;
        }
    };

    while (!alive.empty()) {
        pid_t tid = waitpid(-1, &status, __WALL);
        if (tid < 0) {
            if (errno == EINTR) continue;
            complete = false;
            break;
        }
        if (WIFEXITED(status) || WIFSIGNALED(status)) {
            if (tid == root) {
                root_exited = true;
                root_exit = WIFEXITED(status)
                    ? static_cast<uint32_t>(WEXITSTATUS(status))
                    : static_cast<uint32_t>(128 + WTERMSIG(status));
            }
            exited_tids.insert(tid);
            alive.erase(tid);
            continue;
        }
        if (!WIFSTOPPED(status)) continue;
        alive.insert(tid);
        seen_tids.insert(tid);
        int sig = WSTOPSIG(status);
        unsigned event = static_cast<unsigned>(status) >> 16;

        if (sig == SIGTRAP && event == PTRACE_EVENT_SECCOMP) {
            struct user_regs_struct regs{};
            struct iovec iov{&regs, sizeof(regs)};
            if (ptrace(PTRACE_GETREGSET, tid, NT_PRSTATUS, &iov) != 0) {
                complete = false;
            } else {
                uint64_t nr = regs.orig_rax;
                if (nr == SYS_execve) {
                    if (!saw_initial_exec && tid == root) {
                        saw_initial_exec = true;
                    } else {
                        complete = false;
                    }
                } else if (
#ifdef SYS_execveat
                    nr == SYS_execveat ||
#endif
#ifdef SYS_io_uring_setup
                    nr == SYS_io_uring_setup ||
#endif
                    nr == SYS_socket || nr == SYS_connect) {
                    complete = false;
                } else if (nr == SYS_open || nr == SYS_openat
#ifdef SYS_openat2
                           || nr == SYS_openat2
#endif
                ) {
                    int dirfd = (nr == SYS_open) ? AT_FDCWD : static_cast<int>(regs.rdi);
                    uint64_t p_addr = (nr == SYS_open) ? regs.rdi : regs.rsi;
                    uint64_t flags = 0;
                    bool flags_ok = true;
                    if (nr == SYS_open) {
                        flags = regs.rsi;
                    } else if (nr == SYS_openat) {
                        flags = regs.rdx;
                    } else {
                        flags_ok = read_child_bytes(tid, regs.rdx, &flags, sizeof(flags));
                    }
                    std::string rel, full;
                    if (!flags_ok || !read_child_str(tid, p_addr, rel) || rel.empty() ||
                        !resolve_child_path(tid, dirfd, rel, full)) {
                        complete = false;
                    } else {
                        bool is_write = ((flags & O_ACCMODE) != O_RDONLY) ||
                                        ((flags & (O_CREAT | O_TRUNC | O_APPEND)) != 0);
                        if (is_write) {
                            if (!is_inside_tmpdir(full, tmp_dir) && full != "/dev/null") {
                                complete = false;
                            }
                        } else {
                            bool list_dir = true;
#ifdef O_PATH
                            if (flags & O_PATH) list_dir = false;
#endif
                            record_read_path(full, list_dir);
                        }
                    }
                } else if (nr == SYS_stat || nr == SYS_lstat || nr == SYS_access || nr == SYS_readlink) {
                    std::string rel, full;
                    if (!read_child_str(tid, regs.rdi, rel) || rel.empty() ||
                        !resolve_child_path(tid, AT_FDCWD, rel, full)) {
                        complete = false;
                    } else {
                        record_read_path(full, false);
                    }
                } else if (nr == SYS_newfstatat || nr == SYS_faccessat || nr == SYS_readlinkat
#ifdef SYS_faccessat2
                           || nr == SYS_faccessat2
#endif
#ifdef SYS_statx
                           || nr == SYS_statx
#endif
                ) {
                    int dirfd = static_cast<int>(regs.rdi);
                    std::string rel, full;
                    if (!read_child_str(tid, regs.rsi, rel)) {
                        complete = false;
                    } else if (rel.empty()) {
                        uint64_t at_flags = 0;
                        if (nr == SYS_newfstatat) at_flags = regs.r10;
#ifdef SYS_statx
                        else if (nr == SYS_statx) at_flags = regs.rdx;
#endif
                        if (!(at_flags & AT_EMPTY_PATH)) complete = false;
                    } else if (!resolve_child_path(tid, dirfd, rel, full)) {
                        complete = false;
                    } else {
                        record_read_path(full, false);
                    }
                } else if (nr == SYS_rename || nr == SYS_link) {
                    check_mutation_path(tid, AT_FDCWD, regs.rdi);
                    check_mutation_path(tid, AT_FDCWD, regs.rsi);
                } else if (nr == SYS_renameat
#ifdef SYS_renameat2
                           || nr == SYS_renameat2
#endif
                           || nr == SYS_linkat) {
                    check_mutation_path(tid, static_cast<int>(regs.rdi), regs.rsi);
                    check_mutation_path(tid, static_cast<int>(regs.rdx), regs.r10);
                } else if (nr == SYS_symlink) {
                    check_mutation_path(tid, AT_FDCWD, regs.rsi);
                } else if (nr == SYS_symlinkat) {
                    check_mutation_path(tid, static_cast<int>(regs.rsi), regs.rdx);
                } else if (nr == SYS_unlink || nr == SYS_mkdir || nr == SYS_rmdir ||
                           nr == SYS_creat || nr == SYS_chmod || nr == SYS_truncate) {
                    check_mutation_path(tid, AT_FDCWD, regs.rdi);
                } else if (nr == SYS_unlinkat || nr == SYS_mkdirat || nr == SYS_fchmodat) {
                    check_mutation_path(tid, static_cast<int>(regs.rdi), regs.rsi);
                } else {
                    complete = false;
                }
            }
            ptrace(PTRACE_CONT, tid, 0, 0);
        } else if (sig == SIGTRAP && (event == PTRACE_EVENT_CLONE || event == PTRACE_EVENT_FORK || event == PTRACE_EVENT_VFORK)) {
            unsigned long newtid = 0;
            if (ptrace(PTRACE_GETEVENTMSG, tid, 0, &newtid) == 0 && newtid > 0) {
                pid_t ctid = static_cast<pid_t>(newtid);
                if (!exited_tids.count(ctid)) {
                    alive.insert(ctid);
                }
                seen_tids.insert(ctid);
            }
            ptrace(PTRACE_CONT, tid, 0, 0);
        } else if (sig == SIGTRAP && event == PTRACE_EVENT_EXEC) {
            exec_succeeded = true;
            ptrace(PTRACE_CONT, tid, 0, 0);
        } else if (sig == SIGSTOP && event == 0 && !started_tids.count(tid)) {
            started_tids.insert(tid);
            ptrace(PTRACE_CONT, tid, 0, 0);
        } else {
            ptrace(PTRACE_CONT, tid, 0, sig);
        }
    }

    if (!root_exited || !saw_initial_exec || !exec_succeeded) {
        return lean_io_result_mk_ok(lean_box(0));
    }

    lean_obj_res arr = lean_mk_empty_array_with_capacity(
        lean_box(complete ? observed_paths.size() : 0));
    if (complete && !observed_paths.empty()) {
        std::vector<std::pair<std::string, observed_entry>> vec;
        vec.reserve(observed_paths.size());
        for (auto & kv : observed_paths) {
            vec.emplace_back(kv.first, std::move(kv.second));
        }
        std::vector<path_snapshot> snaps(vec.size());
        unsigned hw = std::thread::hardware_concurrency();
        size_t nthreads = std::min<size_t>(std::min<size_t>(hw ? hw : 4, 16), vec.size());
        if (nthreads <= 1 || vec.size() < 32) {
            for (size_t i = 0; i < vec.size(); ++i) {
                snaps[i] = snapshot_path_verified_post(
                    vec[i].first, vec[i].second.list_dir, vec[i].second.skip_dir_meta,
                    vec[i].second.pre, snap_gen);
            }
        } else {
            std::atomic<size_t> next_idx{0};
            std::vector<std::thread> workers;
            workers.reserve(nthreads);
            for (size_t t = 0; t < nthreads; ++t) {
                workers.emplace_back([&]() {
                    for (;;) {
                        size_t i = next_idx.fetch_add(1, std::memory_order_relaxed);
                        if (i >= vec.size()) break;
                        snaps[i] = snapshot_path_verified_post(
                            vec[i].first, vec[i].second.list_dir, vec[i].second.skip_dir_meta,
                            vec[i].second.pre, snap_gen);
                    }
                });
            }
            for (auto & w : workers) w.join();
        }
        for (size_t i = 0; i < vec.size(); ++i) {
            auto const & pre = vec[i].second.pre;
            auto const & post = snaps[i];
            // Require stability across the entire official read: post-exit snapshot must match
            // the pre-read metadata captured at syscall entry (kind, link target, and stat
            // metadata including dev/ino/mode/nlink/uid/gid/size/mtime/ctime). Any concurrent
            // modification declines publication.
            if (!post.ok || post.kind != pre.kind ||
                post.link_target != pre.link_target || post.meta != pre.meta) {
                complete = false;
                break;
            }
            lean_obj_res tup = mk_pair(
                mk_lean_str(vec[i].first),
                mk_pair(mk_lean_str(post.kind),
                        mk_pair(mk_lean_str(post.hash),
                                mk_pair(mk_lean_str(post.link_target), mk_lean_str(post.meta)))));
            arr = lean_array_push(arr, tup);
        }
        if (!complete) {
            lean_dec(arr);
            arr = lean_mk_empty_array();
        }
    }

    lean_obj_res res = mk_pair(
        lean_box_uint32(root_exit),
        mk_pair(lean_box(complete ? 1 : 0), arr));
    return lean_io_result_mk_ok(mk_some(res));
#endif
}

} // namespace paperlean
} // namespace lean
