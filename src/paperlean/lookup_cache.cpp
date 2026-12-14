/*
Copyright (c) 2026 PaperLean contributors.
Released under Apache 2.0 license as described in the file LICENSE.
*/
#include <atomic>
#include "runtime/object.h"
#include "runtime/thread.h"
#include "paperlean/fast_import.h"

// A cache of each thread for lookups of names in tables of the imported modules, which do not change
// (`Lean.PaperLean.cachedLookup`): an entry is keyed by the addresses of the name and of two tables and
// by the kind of lookup. It takes only persistent names (of imported modules and of compiled code)
// and only tables made persistent for a process-lifetime import. Transient imports own their tables
// even though their module names and constants are persistent objects of regions: retaining such a
// table would let a later cache clear or thread exit traverse a region that has already been freed.
// Region generations also invalidate borrowed names from transient imports before address reuse.

namespace lean {
namespace {
// incremented when a region is freed
std::atomic<size_t> g_regions_freed{0};

struct lookup_cache {
    static constexpr size_t size = 4096;
    static constexpr unsigned max_held = 8;
    struct entry { lean_object * t1; lean_object * t2; lean_object * n; size_t kind; lean_object * r; };
    entry m_tab[size] = {};
    lean_object * m_held[max_held] = {};
    unsigned m_num_held = 0;
    size_t m_regions_freed = 0;

    ~lookup_cache() { clear(); }
    void clear() {
        for (entry & e : m_tab)
            if (e.r) {
                lean_dec(e.r);
                e = entry{};
            }
        for (unsigned i = 0; i < m_num_held; i++) lean_dec(m_held[i]);
        m_num_held = 0;
    }
    // Deterministic slot index from `(kind, held_id(t1), held_id(t2), lean_name_hash(n))` rather than raw
    // pointer addresses: exact pointer identity is still checked on hit, while slot eviction patterns do not
    // depend on ASLR or allocator heap layout across processes (preserving exact heartbeat determinism).
    int held_id(lean_object * t) const {
        if (lean_is_scalar(t)) return 0;
        for (unsigned i = 0; i < m_num_held; i++)
            if (m_held[i] == t) return static_cast<int>(i + 1);
        return -1;
    }
    static size_t slot(size_t kind, int id1, int id2, lean_object * n) {
        uint64_t x = lean_name_hash(n) ^ (static_cast<uint64_t>(id1) << 40) ^
            (static_cast<uint64_t>(id2) << 48) ^ (static_cast<uint64_t>(kind) << 56);
        x ^= x >> 31;
        x *= 0x9E3779B97F4A7C15ull;
        x ^= x >> 29;
        return static_cast<size_t>(x) & (size - 1);
    }
    bool held(lean_object * t) const {
        return held_id(t) >= 0;
    }
    // makes the cache hold `t1` and `t2`, emptying it first if it holds too many tables
    void hold(lean_object * t1, lean_object * t2) {
        if (held(t1) && held(t2)) return;
        if (m_num_held + 2 > max_held) clear();
        for (lean_object * t : {t1, t2})
            if (!held(t)) {
                lean_inc(t);
                m_held[m_num_held++] = t;
            }
    }
};
MK_THREAD_LOCAL_GET_DEF(lookup_cache, get_lookup_cache_core);

lookup_cache & get_lookup_cache() {
    lookup_cache & c = get_lookup_cache_core();
    size_t freed = g_regions_freed.load(std::memory_order_acquire);
    if (c.m_regions_freed != freed) {
        c.clear();
        c.m_regions_freed = freed;
    }
    return c;
}

bool process_lifetime_table(b_obj_arg t) {
    return lean_is_scalar(t) || lean_is_persistent(t);
}

bool cacheable(b_obj_arg t1, b_obj_arg t2, b_obj_arg n) {
    return !lean_is_scalar(n) && lean_is_persistent(n) &&
        process_lifetime_table(t1) && process_lifetime_table(t2);
}
}
}

/* lookupProbe {τ τ' α : Type} (kind : UInt8) (t1 : @& τ) (t2 : @& τ') (n : @& Name) : Option α */
extern "C" LEAN_EXPORT lean_object * lean_paperlean_lookup_probe(uint8_t kind, lean_object * t1, lean_object * t2,
                                                                 lean_object * n) {
    if (!lean::cacheable(t1, t2, n)) return lean_box(0);
    lean::lookup_cache const & c = lean::get_lookup_cache();
    int id1 = c.held_id(t1);
    if (id1 < 0) return lean_box(0);
    int id2 = c.held_id(t2);
    if (id2 < 0) return lean_box(0);
    auto const & e = c.m_tab[lean::lookup_cache::slot(kind, id1, id2, n)];
    if (e.n != n || e.t1 != t1 || e.t2 != t2 || e.kind != kind || !e.r) return lean_box(0);
    lean_inc(e.r);
    return e.r;
}

/* lookupStore {τ τ' α : Type} (kind : UInt8) (t1 : @& τ) (t2 : @& τ') (n : @& Name) (r : α) : α */
extern "C" LEAN_EXPORT lean_object * lean_paperlean_lookup_store(uint8_t kind, lean_object * t1, lean_object * t2,
                                                                 lean_object * n, lean_object * r) {
    if (!lean::cacheable(t1, t2, n)) return r;
    lean::lookup_cache & c = lean::get_lookup_cache();
    c.hold(t1, t2);
    int id1 = c.held_id(t1);
    int id2 = c.held_id(t2);
    auto & e = c.m_tab[lean::lookup_cache::slot(kind, id1, id2, n)];
    if (e.r) lean_dec(e.r);
    // The cache wrapper is bookkeeping, not work of the lookup.
    lean::uncounted_heartbeats uncounted;
    lean_object * cached_r = r;
    if (kind == 0 && !lean_is_scalar(r)) {
        // Clone the `Option.some` shell for the cache so the returned `Option ConstantInfo` stays
        // exclusive (preserving upstream `m[n]?` RC-reuse behavior in callers like `findConstVal?`).
        lean_object * cval = lean_ctor_get(r, 0);
        lean_inc(cval);
        cached_r = lean_alloc_ctor(1, 1, 0);
        lean_ctor_set(cached_r, 0, cval);
    } else {
        lean_inc(cached_r);
    }
    // `some cached_r`
    lean_object * s = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(s, 0, cached_r);
    e = {t1, t2, n, kind, s};
    return r;
}

/* Called when a compacted region is freed (`lean_compacted_region_free`). */
extern "C" LEAN_EXPORT void lean_paperlean_lookup_cache_region_freed() {
    lean::g_regions_freed.fetch_add(1, std::memory_order_release);
}

extern "C" LEAN_EXPORT size_t lean_paperlean_regions_freed() {
    return lean::g_regions_freed.load(std::memory_order_acquire);
}
