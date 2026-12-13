/*
Copyright (c) 2026 PaperLean contributors.
Released under Apache 2.0 license as described in the file LICENSE.
*/
#include <atomic>
#include <cerrno>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <sstream>
#include <string>
#include <vector>
#include <lean/lean.h>
#include "runtime/alloc.h"

#if !defined(LEAN_WINDOWS)
#include <fcntl.h>
#include <sys/stat.h>
#include <unistd.h>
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

} // namespace paperlean
} // namespace lean
