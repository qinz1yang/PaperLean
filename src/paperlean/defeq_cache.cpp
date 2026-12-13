/*
Copyright (c) 2026 PaperLean contributors.
Released under Apache 2.0 license as described in the file LICENSE.
*/
#include <atomic>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <unordered_map>
#include <vector>
#include "runtime/object.h"
#include "runtime/thread.h"
#include "paperlean/fast_import.h"

extern char ** environ;
extern "C" uint8_t lean_expr_eqv(b_lean_obj_arg a, b_lean_obj_arg b);
extern "C" uint8_t lean_name_eq(b_lean_obj_arg a, b_lean_obj_arg b);
extern "C" size_t lean_paperlean_regions_freed();

namespace lean {
namespace {

// PaperLean 16(a): deterministic per-thread cross-call context-keyed defeq cache.
//
// Soundness invariants:
// 1. Only `.permanent` defeq problems (`!lhs.hasMVar && !rhs.hasMVar`, standard config) under an
//    incrementally verified mvar-free `LocalContext` (`!lctx_has_mvar(lctx)`, keeping official
//    v4.36.0's exact 3-field `LocalContext` ABI) are ever cached/reused.
// 2. Entries are keyed by `(env, opts, lctx_or_null, linst, config_key, mode_flags, lhs, rhs)`
//    where `lctx_or_null` is `nullptr` iff `!lhs.hasFVar && !rhs.hasFVar`.
// 3. The cache clears immediately whenever `env` changes, `ngen` rolls back or changes prefix, or
//    a compacted region is freed (`g_regions_freed`).
// 4. Eviction is strictly FIFO over a fixed 2048-slot ring (`m_ring`), so which entries remain in
//    the cache is 100% deterministic and independent of pointer addresses / ASLR.
// 5. All work runs under `uncounted_heartbeats` so cache misses add 0 heartbeats and hits strictly
//    reduce heartbeats.
struct defeq_entry {
    lean_object * env = nullptr;
    lean_object * opts = nullptr;
    lean_object * lctx = nullptr; // nullptr for closed problems
    lean_object * linst = nullptr;
    uint64_t config_key = 0;
    uint64_t mode_flags = 0;
    uint64_t key_hash = 0;
    lean_object * lhs = nullptr;
    lean_object * rhs = nullptr;
    uint8_t result = 0;
    bool occupied = false;
};

struct defeq_key_ref {
    lean_object * opts;
    lean_object * lctx;
    lean_object * linst;
    uint64_t config_key;
    uint64_t mode_flags;
    uint64_t key_hash;
    lean_object * lhs;
    lean_object * rhs;
};

struct defeq_cache {
    static constexpr size_t cap = 2048;
    // Open-addressing bucket table (4x cap, linear probing) indexing into `m_ring`.
    // Only used for lookup; eviction is strictly FIFO via `m_head` so behavior never depends on ASLR.
    static constexpr size_t tab_cap = 8192;
    static constexpr size_t lctx_cap = 64;
    static constexpr size_t node_cap = 256;
    static constexpr int32_t EMPTY = -1;
    static constexpr int32_t TOMB = -2;

    struct ptr_bool_slot {
        lean_object * ptr = nullptr;
        uint8_t val = 0;
    };

    defeq_entry m_ring[cap] = {};
    int32_t m_tab[tab_cap];
    ptr_bool_slot m_lctx_cache[lctx_cap] = {};
    ptr_bool_slot m_node_cache[node_cap] = {};
    bool m_lctx_memo_used = false;
    size_t m_head = 0;
    size_t m_count = 0;
    size_t m_tombstones = 0;
    lean_object * m_last_env = nullptr;
    lean_object * m_last_ngen_prefix = nullptr;
    lean_object * m_last_ngen_idx = nullptr;
    size_t m_regions_freed = 0;

    defeq_cache() {
        for (size_t i = 0; i < tab_cap; i++) m_tab[i] = EMPTY;
    }
    ~defeq_cache() { clear_all(); }

    static uint64_t mix(uint64_t x) {
        x ^= x >> 30;
        x *= 0xbf58476d1ce4e5b9ull;
        x ^= x >> 27;
        x *= 0x94d049bb133111ebull;
        x ^= x >> 31;
        return x;
    }

    static uint64_t hash_key(defeq_key_ref const & k) {
        uint64_t h = k.key_hash;
        h ^= mix(k.config_key);
        h ^= mix(k.mode_flags);
        h ^= mix(reinterpret_cast<uintptr_t>(k.opts));
        h ^= mix(reinterpret_cast<uintptr_t>(k.lctx));
        h ^= mix(reinterpret_cast<uintptr_t>(k.linst));
        return mix(h);
    }

    static bool eq_entry(defeq_entry const & e, defeq_key_ref const & k) {
        return e.key_hash == k.key_hash &&
            e.config_key == k.config_key &&
            e.mode_flags == k.mode_flags &&
            e.opts == k.opts &&
            e.lctx == k.lctx &&
            e.linst == k.linst &&
            (e.lhs == k.lhs || lean_expr_eqv(e.lhs, k.lhs)) &&
            (e.rhs == k.rhs || lean_expr_eqv(e.rhs, k.rhs));
    }

    void release_entry(defeq_entry & e) {
        if (!e.occupied) return;
        if (e.env) lean_dec(e.env);
        if (e.opts) lean_dec(e.opts);
        if (e.lctx) lean_dec(e.lctx);
        if (e.linst) lean_dec(e.linst);
        if (e.lhs) lean_dec(e.lhs);
        if (e.rhs) lean_dec(e.rhs);
        e = defeq_entry{};
    }

    void clear_lctx_memo() {
        if (!m_lctx_memo_used) return;
        for (size_t i = 0; i < lctx_cap; i++) {
            if (m_lctx_cache[i].ptr) {
                lean_dec(m_lctx_cache[i].ptr);
                m_lctx_cache[i].ptr = nullptr;
            }
        }
        for (size_t i = 0; i < node_cap; i++) {
            if (m_node_cache[i].ptr) {
                lean_dec(m_node_cache[i].ptr);
                m_node_cache[i].ptr = nullptr;
            }
        }
        m_lctx_memo_used = false;
    }

    void clear_entries() {
        clear_lctx_memo();
        if (m_count == 0 && m_tombstones == 0) return;
        for (size_t i = 0; i < cap; i++) {
            if (m_ring[i].occupied) release_entry(m_ring[i]);
        }
        for (size_t i = 0; i < tab_cap; i++) m_tab[i] = EMPTY;
        m_head = 0;
        m_count = 0;
        m_tombstones = 0;
    }

    static inline bool expr_has_mvar_raw(lean_object * e) {
        if (lean_is_scalar(e)) return false;
        uint64_t data = lean_ctor_get_uint64(e, lean_ctor_num_objs(e) * sizeof(lean_object *));
        return ((data >> 41) & 3u) != 0;
    }

    static inline bool opt_decl_has_mvar(lean_object * opt) {
        if (lean_is_scalar(opt)) return false; // Option.none
        lean_object * d = lean_ctor_get(opt, 0);
        if (lean_is_scalar(d)) return true; // fail closed
        unsigned tag = lean_obj_tag(d);
        if (tag == 0) {
            // LocalDecl.cdecl (index, fvarId, userName, type, bi, kind)
            return expr_has_mvar_raw(lean_ctor_get(d, 3));
        } else if (tag == 1) {
            // LocalDecl.ldecl (index, fvarId, userName, type, value, nondep, kind)
            return expr_has_mvar_raw(lean_ctor_get(d, 3)) ||
                   expr_has_mvar_raw(lean_ctor_get(d, 4));
        }
        return true; // fail closed
    }

    bool pa_node_has_mvar(lean_object * node) {
        if (lean_is_scalar(node)) return true;
        size_t slot = static_cast<size_t>(mix(reinterpret_cast<uintptr_t>(node))) & (node_cap - 1);
        if (m_node_cache[slot].ptr == node) {
            return m_node_cache[slot].val != 0;
        }
        unsigned tag = lean_obj_tag(node);
        bool res = false;
        if (tag == 1) {
            // PersistentArrayNode.leaf (vs : Array (Option LocalDecl))
            lean_object * vs = lean_ctor_get(node, 0);
            size_t sz = lean_array_size(vs);
            for (size_t i = 0; i < sz; i++) {
                if (opt_decl_has_mvar(lean_array_get_core(vs, i))) {
                    res = true;
                    break;
                }
            }
        } else if (tag == 0) {
            // PersistentArrayNode.node (cs : Array (PersistentArrayNode (Option LocalDecl)))
            lean_object * cs = lean_ctor_get(node, 0);
            size_t sz = lean_array_size(cs);
            for (size_t i = 0; i < sz; i++) {
                if (pa_node_has_mvar(lean_array_get_core(cs, i))) {
                    res = true;
                    break;
                }
            }
        } else {
            res = true; // fail closed
        }
        lean_inc(node);
        if (m_node_cache[slot].ptr) lean_dec(m_node_cache[slot].ptr);
        m_node_cache[slot].ptr = node;
        m_node_cache[slot].val = res ? 1 : 0;
        m_lctx_memo_used = true;
        return res;
    }

    // Exact, incrementally memoized mvar check on standard v4.36.0 `LocalContext` (0 ABI change).
    bool lctx_has_mvar(b_obj_arg lctx) {
        uncounted_heartbeats uncounted;
        size_t freed = lean_paperlean_regions_freed();
        if (m_regions_freed != freed) {
            clear_all();
            m_regions_freed = freed;
        }
        if (lean_is_scalar(lctx) || lean_ctor_num_objs(lctx) < 2) return true;
        size_t slot = static_cast<size_t>(mix(reinterpret_cast<uintptr_t>(lctx))) & (lctx_cap - 1);
        if (m_lctx_cache[slot].ptr == lctx) {
            return m_lctx_cache[slot].val != 0;
        }
        lean_object * decls = lean_ctor_get(lctx, 1);
        if (lean_is_scalar(decls) || lean_ctor_num_objs(decls) < 2) return true;
        lean_object * tail = lean_ctor_get(decls, 1);
        bool res = false;
        size_t tsz = lean_array_size(tail);
        for (size_t i = 0; i < tsz; i++) {
            if (opt_decl_has_mvar(lean_array_get_core(tail, i))) {
                res = true;
                break;
            }
        }
        if (!res) {
            res = pa_node_has_mvar(lean_ctor_get(decls, 0));
        }
        lean_inc(lctx);
        if (m_lctx_cache[slot].ptr) lean_dec(m_lctx_cache[slot].ptr);
        m_lctx_cache[slot].ptr = lctx;
        m_lctx_cache[slot].val = res ? 1 : 0;
        m_lctx_memo_used = true;
        return res;
    }

    void clear_all() {
        clear_entries();
        if (m_last_env) { lean_dec(m_last_env); m_last_env = nullptr; }
        if (m_last_ngen_prefix) { lean_dec(m_last_ngen_prefix); m_last_ngen_prefix = nullptr; }
        if (m_last_ngen_idx) { lean_dec(m_last_ngen_idx); m_last_ngen_idx = nullptr; }
    }

    void rebuild_tab() {
        for (size_t i = 0; i < tab_cap; i++) m_tab[i] = EMPTY;
        m_tombstones = 0;
        for (size_t idx = 0; idx < cap; idx++) {
            defeq_entry const & e = m_ring[idx];
            if (!e.occupied) continue;
            defeq_key_ref kr{e.opts, e.lctx, e.linst, e.config_key, e.mode_flags, e.key_hash, e.lhs, e.rhs};
            size_t slot = static_cast<size_t>(hash_key(kr)) & (tab_cap - 1);
            while (m_tab[slot] >= 0) slot = (slot + 1) & (tab_cap - 1);
            m_tab[slot] = static_cast<int32_t>(idx);
        }
    }

    void tab_remove(size_t idx) {
        defeq_entry const & e = m_ring[idx];
        defeq_key_ref kr{e.opts, e.lctx, e.linst, e.config_key, e.mode_flags, e.key_hash, e.lhs, e.rhs};
        size_t slot = static_cast<size_t>(hash_key(kr)) & (tab_cap - 1);
        for (;;) {
            int32_t v = m_tab[slot];
            if (v == EMPTY) break;
            if (v == static_cast<int32_t>(idx)) {
                m_tab[slot] = TOMB;
                m_tombstones++;
                break;
            }
            slot = (slot + 1) & (tab_cap - 1);
        }
        if (m_tombstones > tab_cap / 4) rebuild_tab();
    }

    void sync_epoch(b_obj_arg env, b_obj_arg ngen) {
        size_t freed = lean_paperlean_regions_freed();
        if (m_regions_freed != freed) {
            clear_all();
            m_regions_freed = freed;
        }
        lean_object * prefix = lean_ctor_get(ngen, 0);
        lean_object * idx = lean_ctor_get(ngen, 1);
        bool reset = false;
        if (m_last_env != env) {
            reset = true;
        } else if (m_last_ngen_prefix == nullptr ||
                   (prefix != m_last_ngen_prefix && !lean_name_eq(prefix, m_last_ngen_prefix)) ||
                   lean_nat_lt(idx, m_last_ngen_idx)) {
            reset = true;
        }
        if (reset) {
            clear_all();
            lean_inc(env);
            lean_inc(prefix);
            lean_inc(idx);
            m_last_env = env;
            m_last_ngen_prefix = prefix;
            m_last_ngen_idx = idx;
        } else if (idx != m_last_ngen_idx) {
            lean_inc(idx);
            lean_dec(m_last_ngen_idx);
            m_last_ngen_idx = idx;
        }
    }

    // Returns 0 = false, 1 = true, 2 = miss (matches Lean `LBool` tags: false=0, true=1, undef=2).
    uint8_t probe(b_obj_arg env, b_obj_arg opts, b_obj_arg lctx, b_obj_arg linst,
                  uint64_t config_key, uint64_t mode_flags, uint64_t key_hash,
                  b_obj_arg lhs, b_obj_arg rhs, b_obj_arg ngen) {
        uncounted_heartbeats uncounted;
        sync_epoch(env, ngen);
        if (m_count == 0) return 2;
        defeq_key_ref kr{opts, lctx, linst, config_key, mode_flags, key_hash, lhs, rhs};
        size_t slot = static_cast<size_t>(hash_key(kr)) & (tab_cap - 1);
        for (;;) {
            int32_t v = m_tab[slot];
            if (v == EMPTY) return 2;
            if (v >= 0 && eq_entry(m_ring[v], kr)) {
                return m_ring[v].result ? 1 : 0;
            }
            slot = (slot + 1) & (tab_cap - 1);
        }
    }

    void store(b_obj_arg env, b_obj_arg opts, b_obj_arg lctx, b_obj_arg linst,
               uint64_t config_key, uint64_t mode_flags, uint64_t key_hash,
               b_obj_arg lhs, b_obj_arg rhs, b_obj_arg ngen, uint8_t result) {
        uncounted_heartbeats uncounted;
        sync_epoch(env, ngen);
        defeq_key_ref kr{opts, lctx, linst, config_key, mode_flags, key_hash, lhs, rhs};
        size_t slot = static_cast<size_t>(hash_key(kr)) & (tab_cap - 1);
        size_t first_tomb = tab_cap;
        for (;;) {
            int32_t v = m_tab[slot];
            if (v == EMPTY) break;
            if (v == TOMB) {
                if (first_tomb == tab_cap) first_tomb = slot;
            } else if (eq_entry(m_ring[v], kr)) {
                m_ring[v].result = result ? 1 : 0;
                return;
            }
            slot = (slot + 1) & (tab_cap - 1);
        }
        size_t ring_idx = m_head;
        if (m_ring[ring_idx].occupied) {
            tab_remove(ring_idx);
            release_entry(m_ring[ring_idx]);
            m_count--;
            // Re-find insert slot after possible rebuild in tab_remove
            slot = static_cast<size_t>(hash_key(kr)) & (tab_cap - 1);
            first_tomb = tab_cap;
            while (m_tab[slot] >= 0) slot = (slot + 1) & (tab_cap - 1);
            if (m_tab[slot] == TOMB) first_tomb = slot;
        }
        size_t ins = (first_tomb != tab_cap) ? first_tomb : slot;
        if (m_tab[ins] == TOMB) m_tombstones--;
        lean_inc(env);
        lean_inc(opts);
        if (lctx) lean_inc(lctx);
        lean_inc(linst);
        lean_inc(lhs);
        lean_inc(rhs);
        m_ring[ring_idx] = defeq_entry{
            env, opts, lctx, linst, config_key, mode_flags, key_hash, lhs, rhs,
            static_cast<uint8_t>(result ? 1 : 0), true
        };
        m_tab[ins] = static_cast<int32_t>(ring_idx);
        m_head = (m_head + 1) & (cap - 1);
        m_count++;
    }
};

MK_THREAD_LOCAL_GET_DEF(defeq_cache, get_defeq_cache);

struct tc_proof_frame {
    lean_object * proof = nullptr;
    bool had_nested = false;
};

struct tc_proof_stack {
    std::vector<tc_proof_frame> frames;
    ~tc_proof_stack() {
        for (auto & f : frames) {
            if (f.proof) lean_dec(f.proof);
        }
    }
};

MK_THREAD_LOCAL_GET_DEF(tc_proof_stack, get_tc_proof_stack);

int env_flag_override_uncached(char const * name) {
    char const * v = std::getenv(name);
    if (!v || !*v) return 2;
    if (std::strcmp(v, "0") == 0) return 0;
    if (std::strcmp(v, "1") == 0) return 1;
    return 2;
}

struct cached_env_flags {
    char ** last_environ = nullptr;
    uint8_t defeq_flag = 2;
    uint8_t tc_flag = 2;
    bool valid = false;

    void refresh() {
        char ** cur = environ;
        if (!valid || cur != last_environ) {
            char const * exact = std::getenv("PAPERLEAN_EXACT");
            bool is_exact = (exact && std::strcmp(exact, "1") == 0);
            int df = env_flag_override_uncached("PAPERLEAN_DEFEQ_CACHE");
            int tf = env_flag_override_uncached("PAPERLEAN_TC_CROSS_CMD_CACHE");
            defeq_flag = static_cast<uint8_t>((df == 2 && is_exact) ? 0 : df);
            tc_flag = static_cast<uint8_t>((tf == 2 && is_exact) ? 0 : tf);
            last_environ = cur;
            valid = true;
        }
    }
};

thread_local cached_env_flags t_env_flags;

} // namespace
} // namespace lean

/* Exact, incrementally memoized `LocalContext` mvar check without changing `LocalContext` ABI. */
extern "C" LEAN_EXPORT uint8_t lean_paperlean_lctx_has_mvar(b_lean_obj_arg lctx) {
    return lean::get_defeq_cache().lctx_has_mvar(lctx) ? 1 : 0;
}

/* Probe cross-call context-keyed defeq cache: returns LBool (0=false, 1=true, 2=undef). */
extern "C" LEAN_EXPORT uint8_t lean_paperlean_defeq_probe(
    b_lean_obj_arg env, b_lean_obj_arg opts, uint8_t is_closed, b_lean_obj_arg lctx, b_lean_obj_arg linst,
    uint64_t config_key, uint64_t mode_flags, uint64_t key_hash,
    b_lean_obj_arg lhs, b_lean_obj_arg rhs, b_lean_obj_arg ngen) {
    return lean::get_defeq_cache().probe(
        env, opts, is_closed ? nullptr : lctx, linst, config_key, mode_flags, key_hash, lhs, rhs, ngen);
}

/* Store into cross-call context-keyed defeq cache. */
extern "C" LEAN_EXPORT lean_obj_res lean_paperlean_defeq_store(
    b_lean_obj_arg env, b_lean_obj_arg opts, uint8_t is_closed, b_lean_obj_arg lctx, b_lean_obj_arg linst,
    uint64_t config_key, uint64_t mode_flags, uint64_t key_hash,
    b_lean_obj_arg lhs, b_lean_obj_arg rhs, b_lean_obj_arg ngen, uint8_t result) {
    lean::get_defeq_cache().store(
        env, opts, is_closed ? nullptr : lctx, linst, config_key, mode_flags, key_hash, lhs, rhs, ngen, result);
    return lean_box(0);
}

/* Clear cross-call defeq cache on this thread. */
extern "C" LEAN_EXPORT lean_obj_res lean_paperlean_defeq_clear() {
    lean::get_defeq_cache().clear_all();
    return lean_box(0);
}

/* Env-var A/B override for 16(a) (`PAPERLEAN_DEFEQ_CACHE=0/1`), returns 0=force-off, 1=force-on, 2=use-option. */
extern "C" LEAN_EXPORT uint8_t lean_paperlean_defeq_cache_env() {
    lean::t_env_flags.refresh();
    return lean::t_env_flags.defeq_flag;
}

/* Env-var A/B override for 16(b) (`PAPERLEAN_TC_CROSS_CMD_CACHE=0/1`), returns 0=force-off, 1=force-on, 2=use-option. */
extern "C" LEAN_EXPORT uint8_t lean_paperlean_tc_cross_cmd_env() {
    lean::t_env_flags.refresh();
    return lean::t_env_flags.tc_flag;
}

/* Fast O(1) check whether a 16(b) proof frame is currently recording on this thread. */
extern "C" LEAN_EXPORT uint8_t lean_paperlean_tc_proof_active() {
    auto & st = lean::get_tc_proof_stack();
    if (st.frames.empty()) return 0;
    auto const & top = st.frames.back();
    return (!top.had_nested && top.proof != nullptr) ? 1 : 0;
}

/* Phase 16(b): thread-local proof recorder stack for cross-command typeclass reuse.
   All operations run under `uncounted_heartbeats` so proof tracking adds 0 heartbeats. */
extern "C" LEAN_EXPORT lean_obj_res lean_paperlean_tc_proof_push(lean_obj_arg init_proof) {
    lean::uncounted_heartbeats uncounted;
    auto & st = lean::get_tc_proof_stack();
    if (!st.frames.empty()) {
        st.frames.back().had_nested = true;
    }
    lean::tc_proof_frame f;
    f.proof = init_proof;
    st.frames.push_back(f);
    return lean_box(0);
}

extern "C" LEAN_EXPORT lean_obj_res lean_paperlean_tc_proof_mark_nested() {
    auto & st = lean::get_tc_proof_stack();
    if (!st.frames.empty()) {
        st.frames.back().had_nested = true;
    }
    return lean_box(0);
}

/* Takes the active proof object (moving ownership to caller so refcount stays 1 for in-place updates).
   Returns `Option α` (`none` if no active frame or already invalidated by a nested call). */
extern "C" LEAN_EXPORT lean_obj_res lean_paperlean_tc_proof_take() {
    lean::uncounted_heartbeats uncounted;
    auto & st = lean::get_tc_proof_stack();
    if (st.frames.empty()) return lean_box(0);
    auto & top = st.frames.back();
    if (top.had_nested || top.proof == nullptr) return lean_box(0);
    lean_object * p = top.proof;
    top.proof = nullptr;
    lean_object * r = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(r, 0, p);
    return r;
}

/* Returns the updated proof object to the active frame. */
extern "C" LEAN_EXPORT lean_obj_res lean_paperlean_tc_proof_put(lean_obj_arg proof) {
    lean::uncounted_heartbeats uncounted;
    auto & st = lean::get_tc_proof_stack();
    if (st.frames.empty()) {
        lean_dec(proof);
        return lean_box(0);
    }
    auto & top = st.frames.back();
    if (top.proof) lean_dec(top.proof);
    top.proof = proof;
    return lean_box(0);
}

/* Pops the active frame and returns `Option α` (`none` if a nested search occurred). */
extern "C" LEAN_EXPORT lean_obj_res lean_paperlean_tc_proof_pop() {
    lean::uncounted_heartbeats uncounted;
    auto & st = lean::get_tc_proof_stack();
    if (st.frames.empty()) return lean_box(0);
    auto top = st.frames.back();
    st.frames.pop_back();
    if (top.had_nested || top.proof == nullptr) {
        if (top.proof) lean_dec(top.proof);
        return lean_box(0);
    }
    lean_object * r = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(r, 0, top.proof);
    return r;
}
