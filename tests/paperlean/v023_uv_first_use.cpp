// Copyright (c) 2026 PaperLean contributors. Released under Apache 2.0.
#include <atomic>
#include <chrono>
#include <cstdio>
#include <cstring>
#include <thread>
#include <vector>
#ifdef __APPLE__
#include <mach/mach.h>
#else
#include <dirent.h>
#endif

extern "C" void lean_initialize_runtime_module();
extern "C" unsigned char lean_uv_event_loop_alive();

static int thread_count() {
#ifdef __APPLE__
    thread_act_array_t threads;
    mach_msg_type_number_t count;
    if (task_threads(mach_task_self(), &threads, &count) != KERN_SUCCESS) return -1;
    for (unsigned i = 0; i < count; ++i)
        mach_port_deallocate(mach_task_self(), threads[i]);
    vm_deallocate(mach_task_self(), reinterpret_cast<vm_address_t>(threads), count * sizeof(thread_t));
    return count;
#else
    // Lean's own threads only: on Linux, libuv's default loop (created by the runtime's initialization,
    // as in official Lean) may use io_uring with a kernel submission-queue polling thread (`iou-sqp-<pid>`)
    // and io workers (`iou-wrk-<pid>`); they are the kernel's, not libuv workers of the runtime. They are
    // told by the kernel's PF_IO_WORKER flag (0x10, `/proc/<pid>/task/<tid>/stat` field 9), which they
    // have from their creation: their names come only when they first run, until then they have the
    // process's own name (a race that made this test fail about once in 70 runs under load).
    DIR * dir = opendir("/proc/self/task");
    if (!dir) return -1;
    int count = 0;
    while (auto * e = readdir(dir)) {
        if (e->d_name[0] == '.') continue;
        char path[64], stat[1024] = {0};
        std::snprintf(path, sizeof(path), "/proc/self/task/%s/stat", e->d_name);
        FILE * f = std::fopen(path, "r");
        if (!f) continue; // a thread that has just exited
        size_t n = std::fread(stat, 1, sizeof(stat) - 1, f);
        std::fclose(f);
        stat[n] = 0;
        // the fields after the name, which ends with the last ')': state ppid pgrp session tty_nr tpgid flags
        // (by hand: with glibc 2.38's headers `sscanf` and `strtoul` become `__isoc23_*`, which the older
        // glibc that `leanc` links against lacks)
        char const * p = std::strrchr(stat, ')');
        if (!p) return -1;
        ++p;
        for (int field = 0; field < 6; field++) {
            while (*p == ' ') p++;
            while (*p && *p != ' ') p++;
        }
        while (*p == ' ') p++;
        if (*p < '0' || *p > '9') return -1;
        unsigned long flags = 0;
        for (; *p >= '0' && *p <= '9'; p++) flags = flags * 10 + static_cast<unsigned long>(*p - '0');
        if (flags & 0x10) continue;
        ++count;
    }
    closedir(dir);
    return count;
#endif
}

int main() {
    int initial = thread_count();
    lean_initialize_runtime_module();
    if (initial < 1 || thread_count() != initial) {
        std::fputs("runtime started an unused worker\n", stderr);
        return 1;
    }
    constexpr int n = 12;
    std::atomic<int> ready{0}, alive{0};
    std::vector<std::thread> threads;
    for (int i = 0; i < n; ++i) threads.emplace_back([&] {
        ++ready;
        while (ready.load() != n) std::this_thread::yield();
        if (lean_uv_event_loop_alive()) ++alive;
    });
    for (auto & t : threads) t.join();
    // `Loop.alive` (Lean v4.36.0) reports pending work only, which an idle loop does not have
    if (alive.load() != 0) return 2;
    for (int i = 0; i < 100 && thread_count() != initial + 1; ++i)
        std::this_thread::sleep_for(std::chrono::milliseconds(2));
    if (thread_count() != initial + 1) {
        std::fputs("concurrent first requests must share exactly one worker\n", stderr);
        return 3;
    }
}
