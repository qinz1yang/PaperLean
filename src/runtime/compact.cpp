/*
Copyright (c) 2018 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
Modified by PaperLean.
*/
#include <algorithm>
#include <string>
#include <unordered_map>
#include <vector>
#include <cstring>
#include <cstdlib>
#include <new>
#include <lean/lean.h>
#include "runtime/hash.h"
#include "runtime/compact.h"
#include "runtime/exception.h"
#include "util/alloc.h"

#ifdef LEAN_WINDOWS
#include <windows.h>  // must precede <psapi.h>: it relies on `WINBOOL`/`DWORD`/`WINAPI` from here
#include <psapi.h>
#else
#include <sys/mman.h>
#include <dlfcn.h>
#endif

#ifdef __APPLE__
#include <mach-o/dyld.h>
#include <mach-o/getsect.h>
#elif !defined(LEAN_WINDOWS)
#include <link.h>
#endif

#define LEAN_COMPACTOR_INIT_SZ 1024*1024
// PaperLean: initial capacities of the open-addressing tables below (powers of two; they double when half full).
// The node-based set this replaces started with 2^20 buckets (8 MB) per compactor, i.e. per module and part chain.
#define LEAN_MAX_SHARING_TABLE_INITIAL_SIZE (1u << 14)
#define LEAN_OBJ_TABLE_INITIAL_LOG2 14

// uncomment to track the number of each kind of object in an .olean file
// #define LEAN_TAG_COUNTERS

namespace lean {

// PaperLean: the structural-sharing table is an open-addressing set of the compacted objects' (offset, size, hash)
// (linear probing, power-of-two capacity, at most half full) instead of a node-based `unordered_set`. An object is
// inserted only when no byte-equal one is present, so every content occurs at most once and a lookup's result is a
// function of the contents alone: the emitted bytes are the same as with the node-based set. The stored 64-bit hash
// (the same `hash_str` as before) avoids most `memcmp`s and any rehashing of object bytes when the table grows.
struct object_compactor::max_sharing_table {
    struct entry { size_t m_offset; size_t m_size; uint64 m_hash; };  // m_size == 0: empty slot
    entry * m_table;
    size_t m_mask;
    size_t m_count = 0;
    // The offsets of the bignums by their values: their bytes hold a pointer to their digits, which
    // `m_table` would compare.
    std::unordered_map<std::string, size_t> m_mpz_table;
    max_sharing_table():
        m_table(static_cast<entry *>(calloc(LEAN_MAX_SHARING_TABLE_INITIAL_SIZE, sizeof(entry)))),
        m_mask(LEAN_MAX_SHARING_TABLE_INITIAL_SIZE - 1) {
        if (!m_table) throw std::bad_alloc();
    }
    ~max_sharing_table() { free(m_table); }
    max_sharing_table(max_sharing_table const &) = delete;
    max_sharing_table & operator=(max_sharing_table const &) = delete;
    void grow() {
        size_t old_cap = m_mask + 1;
        size_t new_cap = old_cap * 2;
        entry * nt = static_cast<entry *>(calloc(new_cap, sizeof(entry)));
        if (!nt) throw std::bad_alloc();
        size_t nmask = new_cap - 1;
        for (size_t j = 0; j < old_cap; j++) {
            entry const & e = m_table[j];
            if (e.m_size == 0) continue;
            size_t i = static_cast<size_t>(e.m_hash) & nmask;
            while (nt[i].m_size != 0) i = (i + 1) & nmask;
            nt[i] = e;
        }
        free(m_table);
        m_table = nt;
        m_mask = nmask;
    }
};

static inline size_t obj_table_hash(object * o, unsigned shift) {
    // Fibonacci hashing of the address: the top bits of the product
    return static_cast<size_t>((reinterpret_cast<uint64>(o) * 0x9E3779B97F4A7C15ull) >> shift);
}

bool object_compactor::obj_find(object * o, object_offset & r) const {
    size_t i = obj_table_hash(o, m_obj_shift);
    for (;;) {
        obj_entry const & e = m_obj_table[i];
        if (e.m_key == nullptr) return false;
        if (e.m_key == o) { r = e.m_val; return true; }
        i = (i + 1) & m_obj_mask;
    }
}

void object_compactor::obj_grow() {
    size_t old_cap = m_obj_mask + 1;
    size_t new_cap = old_cap * 2;
    obj_entry * nt = static_cast<obj_entry *>(calloc(new_cap, sizeof(obj_entry)));
    if (!nt) throw std::bad_alloc();
    unsigned nshift = m_obj_shift - 1;
    size_t nmask = new_cap - 1;
    for (size_t j = 0; j < old_cap; j++) {
        obj_entry const & e = m_obj_table[j];
        if (e.m_key == nullptr) continue;
        size_t i = obj_table_hash(e.m_key, nshift);
        while (nt[i].m_key != nullptr) i = (i + 1) & nmask;
        nt[i] = e;
    }
    free(m_obj_table);
    m_obj_table = nt;
    m_obj_mask = nmask;
    m_obj_shift = nshift;
}

// insert if absent, as `unordered_map::insert`
void object_compactor::obj_insert(object * o, object_offset off) {
    if ((m_obj_count + 1) * 2 > m_obj_mask + 1) obj_grow();
    size_t i = obj_table_hash(o, m_obj_shift);
    for (;;) {
        obj_entry & e = m_obj_table[i];
        if (e.m_key == o) return;
        if (e.m_key == nullptr) { e.m_key = o; e.m_val = off; m_obj_count++; return; }
        i = (i + 1) & m_obj_mask;
    }
}

LEAN_EXPORT std::vector<lib_info> get_loaded_libs() {
    std::vector<lib_info> libs;
#ifdef LEAN_WINDOWS
    HANDLE proc = GetCurrentProcess();
    std::vector<HMODULE> mods(128);
    DWORD needed;
    if (!EnumProcessModules(proc, mods.data(), mods.size() * sizeof(HMODULE), &needed))
        return libs;
    unsigned n = needed / sizeof(HMODULE);
    if (n > mods.size()) {
        mods.resize(n);
        if (!EnumProcessModules(proc, mods.data(), mods.size() * sizeof(HMODULE), &needed))
            return libs;
    } else {
        mods.resize(n);
    }
    for (HMODULE h : mods) {
        MODULEINFO mi;
        if (!GetModuleInformation(proc, h, &mi, sizeof(mi))) continue;
        char path[MAX_PATH];
        if (!GetModuleFileNameA(h, path, sizeof(path))) continue;
        libs.push_back({reinterpret_cast<size_t>(mi.lpBaseOfDll), path});
    }
#elif defined(__APPLE__)
    uint32_t n = _dyld_image_count();
    for (uint32_t i = 0; i < n; i++) {
        const struct mach_header * hdr = _dyld_get_image_header(i);
        if (!hdr) continue;
        const char * name = _dyld_get_image_name(i);
        if (!name) continue;
        libs.push_back({reinterpret_cast<size_t>(hdr), name});
    }
#else
    // Linux: use dl_iterate_phdr
    dl_iterate_phdr([](struct dl_phdr_info * info, size_t, void * data) -> int {
        std::vector<lib_info> * libs = static_cast<std::vector<lib_info> *>(data);
        const char * name = info->dlpi_name;
        libs->push_back({info->dlpi_addr, name ? name : ""});
        return 0;
    }, &libs);
#endif
    std::sort(libs.begin(), libs.end(), [](lib_info const & a, lib_info const & b) { return a.base_addr < b.base_addr; });
    return libs;
}

std::vector<lib_info> object_compactor::used_libs() const {
    // Mark each loaded library that contains a compacted closure's `m_fun` pointer. The recorded
    // offsets are relative to `m_begin`, and `m_fun` still holds the raw (un-relocated) code
    // pointer at this point, so it identifies the library directly.
    std::vector<bool> used(m_libs.size(), false);
    for (size_t off : m_closure_offsets) {
        size_t fn = reinterpret_cast<size_t>(
            *reinterpret_cast<void * const *>(static_cast<char const *>(m_begin) + off));
        std::vector<lib_info>::const_iterator it =
            std::upper_bound(m_libs.begin(), m_libs.end(), fn,
                [](size_t addr, lib_info const & lib) { return addr < lib.base_addr; });
        if (it == m_libs.begin())
            throw exception("closure function pointer does not belong to any loaded library");
        used[(it - 1) - m_libs.begin()] = true;
    }
    std::vector<lib_info> result;
    for (size_t i = 0; i < m_libs.size(); i++)
        if (used[i]) result.push_back(m_libs[i]);
    return result;
}

object_compactor::object_compactor(void * base_addr, std::vector<region_view> dep_regions,
                                   bool allow_closures):
    m_max_sharing_table(new max_sharing_table()),
    m_dep_regions(std::move(dep_regions)),
    m_libs(get_loaded_libs()),
    m_allow_closures(allow_closures),
    m_base_addr(base_addr),
    m_begin(malloc(LEAN_COMPACTOR_INIT_SZ)),
    m_end(m_begin),
    m_capacity(static_cast<char*>(m_begin) + LEAN_COMPACTOR_INIT_SZ) {
    // Sort dep regions by `begin` address for binary search in `to_offset`.
    std::sort(m_dep_regions.begin(), m_dep_regions.end(),
              [](region_view const & a, region_view const & b) { return a.begin < b.begin; });
    m_obj_table = static_cast<obj_entry *>(calloc(size_t(1) << LEAN_OBJ_TABLE_INITIAL_LOG2, sizeof(obj_entry)));
    if (!m_obj_table) throw std::bad_alloc();
    m_obj_mask = (size_t(1) << LEAN_OBJ_TABLE_INITIAL_LOG2) - 1;
    m_obj_shift = 64 - LEAN_OBJ_TABLE_INITIAL_LOG2;
}

object_compactor::~object_compactor() {
    free(m_obj_table);
    free(m_begin);
}

/*
  Remark: g_null_offset must NOT be a valid Lean scalar value (e.g., static_cast<size_t>(-1)).
  Recall that Lean scalar are odd size_t values. So, we use (static_cast<size_t>(-1) - 1) which is an even number.
  In the past we used `static_cast<size_t>(-1)`, and it caused nontermination in the object compactor.
*/
object_offset g_null_offset = reinterpret_cast<object_offset>(static_cast<size_t>(-1) - 1);

void * object_compactor::alloc(size_t sz) {
    size_t rem = sz % sizeof(void*);
    if (rem != 0)
        sz = sz + sizeof(void*) - rem;
    while (static_cast<char*>(m_end) + sz > m_capacity) {
        size_t new_capacity = capacity()*2;
        void * new_begin = malloc(new_capacity);
        memcpy(new_begin, m_begin, size());
        m_end      = static_cast<char*>(new_begin) + size();
        m_capacity = static_cast<char*>(new_begin) + new_capacity;
        free(m_begin);
        m_begin    = new_begin;
    }
    void * r = m_end;
    memset(r, 0, sz);
    m_end = static_cast<char*>(m_end) + sz;
    lean_assert(m_end <= m_capacity);
    return r;
}

object_offset object_compactor::save(object * o, object * new_o) {
    lean_assert(m_begin <= new_o && new_o < m_end);
    object_offset off = reinterpret_cast<object_offset>(reinterpret_cast<char*>(new_o) - reinterpret_cast<char*>(m_begin) + reinterpret_cast<size_t>(m_base_addr));
    obj_insert(o, off);
    return off;
}

object_offset object_compactor::save_max_sharing(object * o, object * new_o, size_t new_o_sz) {
    max_sharing_table & t = *m_max_sharing_table;
    char * begin = static_cast<char*>(m_begin);
    size_t new_off = reinterpret_cast<char*>(new_o) - begin;
    uint64 h = hash_str(new_o_sz, reinterpret_cast<unsigned char const *>(new_o), 17);
    if ((t.m_count + 1) * 2 > t.m_mask + 1) t.grow();
    size_t i = static_cast<size_t>(h) & t.m_mask;
    for (;;) {
        max_sharing_table::entry & e = t.m_table[i];
        if (e.m_size == 0) {
            e.m_offset = new_off; e.m_size = new_o_sz; e.m_hash = h; t.m_count++;
            break;
        }
        if (e.m_hash == h && e.m_size == new_o_sz && memcmp(begin + e.m_offset, new_o, new_o_sz) == 0) {
            m_end = new_o;
            new_o = reinterpret_cast<lean_object*>(begin + e.m_offset);
            break;
        }
        i = (i + 1) & t.m_mask;
    }
    return save(o, new_o);
}

object_offset object_compactor::save_max_sharing_mpz(object * o, object * new_o, bool neg, void const * digits, size_t digits_sz) {
    std::string value(reinterpret_cast<char const *>(digits), digits_sz);
    value.push_back(neg ? '-' : '+');
    auto r = m_max_sharing_table->m_mpz_table.insert({std::move(value), static_cast<size_t>(reinterpret_cast<char*>(new_o) - reinterpret_cast<char*>(m_begin))});
    if (!r.second) {
        m_end = new_o;
        new_o = reinterpret_cast<lean_object*>(reinterpret_cast<char*>(m_begin) + r.first->second);
    }
    return save(o, new_o);
}

object_offset object_compactor::to_offset(object * o) {
    if (lean_is_scalar(o)) {
        return o;
    } else {
        object_offset found;
        if (obj_find(o, found)) {
            return found;
        }
        // Only check dep regions for non-heap objects
        if (!m_dep_regions.empty() && !lean_has_rc(o)) {
            // Binary search dep regions (sorted by begin)
            char * addr = reinterpret_cast<char *>(o);
            // Find the first region whose begin > addr, then step back
            std::vector<region_view>::iterator upper = std::upper_bound(
                m_dep_regions.begin(), m_dep_regions.end(), addr,
                [](char * a, region_view const & r) { return a < static_cast<char *>(r.begin); });
            if (upper != m_dep_regions.begin()) {
                region_view const & region = *(upper - 1);
                char * region_end = static_cast<char *>(region.begin) + region.size;
                if (addr < region_end) {
                    // Object is in this dep region, compute its base_addr-relative pointer
                    object_offset off = reinterpret_cast<object_offset>(
                        reinterpret_cast<size_t>(region.base_addr) + (addr - static_cast<char *>(region.begin)));
                    obj_insert(o, off);
                    return off;
                }
            }
        }
        return compact(o);
    }
}

object_offset object_compactor::compact(object * o) {
    lean_assert(!lean_is_scalar(o));
#ifdef LEAN_TAG_COUNTERS
    g_tag_counters[lean_ptr_tag(o)]++;
#endif
    switch (lean_ptr_tag(o)) {
    case LeanClosure:         return insert_closure(o);
    case LeanArray:           return insert_array(o);
    case LeanScalarArray:     return insert_sarray(o);
    case LeanString:          return insert_string(o);
    case LeanMPZ:             return insert_mpz(o);
    case LeanThunk:           return insert_thunk(o);
    case LeanTask:            return insert_task(o);
    case LeanPromise:         return insert_promise(o);
    case LeanRef:             return insert_ref(o);
    case LeanExternal:        throw exception("external objects cannot be compacted");
    case LeanReserved:        lean_unreachable();
    default:                  return insert_constructor(o);
    }
}

object * object_compactor::copy_object(object * o, size_t sz) {
    if (sz == 0) sz = lean_object_byte_size(o);
    void * mem = alloc(sz);
    memcpy(mem, o, sz);
    object * r = static_cast<object*>(mem);
    lean_set_non_heap_header(r, sz, lean_ptr_tag(o), lean_ptr_other(o));
    lean_assert(!lean_has_rc(r));
    lean_assert(lean_ptr_tag(r) == lean_ptr_tag(o));
    lean_assert(lean_ptr_other(r) == lean_ptr_other(o));
    return r;
}

object_offset object_compactor::insert_sarray(object * o) {
    size_t sz        = lean_sarray_size(o);
    unsigned elem_sz = lean_sarray_elem_size(o);
    size_t obj_sz = lean_usize_add_checked(sizeof(lean_sarray_object), lean_usize_mul_checked(elem_sz, sz));
    lean_sarray_object * new_o = (lean_sarray_object*)alloc(obj_sz);
    lean_set_non_heap_header_for_big((lean_object*)new_o, LeanScalarArray, elem_sz);
    new_o->m_size     = sz;
    new_o->m_capacity = sz;
    memcpy(new_o->m_data, lean_to_sarray(o)->m_data, elem_sz*sz);
    return save_max_sharing(o, (lean_object*)new_o, obj_sz);
}

object_offset object_compactor::insert_string(object * o) {
    size_t sz        = lean_string_size(o);
    size_t len       = lean_string_len(o);
    size_t obj_sz = lean_usize_add_checked(sizeof(lean_string_object), sz);
    lean_string_object * new_o = (lean_string_object*)alloc(obj_sz);
    lean_set_non_heap_header_for_big((lean_object*)new_o, LeanString, 0);
    new_o->m_size     = sz;
    new_o->m_capacity = sz;
    new_o->m_length   = len;
    memcpy(new_o->m_data, lean_to_string(o)->m_data, sz);
    return save_max_sharing(o, (lean_object*)new_o, obj_sz);
}

// #define ShowCtors

// `m_tmp` is used as a recursion stack: each `insert_*` with children reserves a
// window `[base, base + n)` for its child offsets and pops it before returning, so
// nested calls never share slots and arbitrarily large arrays stay off the C stack.
object_offset object_compactor::insert_constructor(object * o) {
    unsigned num_objs = lean_ctor_num_objs(o);
    size_t base = m_tmp.size();
    m_tmp.resize(base + num_objs);
    for (unsigned i = 0; i < num_objs; i++) {
        object_offset c = to_offset(cnstr_get(o, i));
        m_tmp[base + i] = c;
    }
    object * new_o = copy_object(o);
    for (unsigned i = 0; i < num_objs; i++)
        lean_ctor_set(new_o, i, m_tmp[base + i]);
    m_tmp.resize(base);
    return save_max_sharing(o, new_o, lean_object_byte_size(o));
}

object_offset object_compactor::insert_array(object * o) {
    size_t sz = array_size(o);
    size_t base = m_tmp.size();
    m_tmp.resize(base + sz);
    for (size_t i = 0; i < sz; i++) {
        object_offset c = to_offset(array_get(o, i));
        m_tmp[base + i] = c;
    }
    size_t obj_sz = lean_usize_add_checked(sizeof(lean_array_object), lean_usize_mul_checked(sizeof(void*), sz));
    lean_array_object * new_o = (lean_array_object*)alloc(obj_sz);
    lean_set_non_heap_header_for_big((lean_object*)new_o, LeanArray, 0);
    new_o->m_size     = sz;
    new_o->m_capacity = sz;
    for (size_t i = 0; i < sz; i++)
        lean_array_set_core((lean_object*)new_o, i, m_tmp[base + i]);
    m_tmp.resize(base);
    return save_max_sharing(o, (lean_object*)new_o, obj_sz);
}

object_offset object_compactor::insert_thunk(object * o) {
    object_offset c = to_offset(lean_thunk_get(o));
    size_t sz = sizeof(lean_thunk_object);
    object * r = copy_object(o, sz);
    lean_to_thunk(r)->m_value = c;
    return save_max_sharing(o, r, sz);
}

object_offset object_compactor::insert_ref(object * o) {
    object_offset c = to_offset(lean_to_ref(o)->m_value);
    size_t sz = sizeof(lean_ref_object);
    object * r = copy_object(o, sz);
    lean_to_ref(r)->m_value = c;
    // must NOT be max-shared
    return save(o, r);
}

object_offset object_compactor::insert_task(object * o) {
    object_offset c = to_offset(lean_task_get(o));
    size_t sz = sizeof(lean_task_object);
    object * r = copy_object(o, sz);
    lean_assert(lean_to_task(r)->m_imp == nullptr);
    lean_to_task(r)->m_value = c;
    return save_max_sharing(o, r, sz);
}

object_offset object_compactor::insert_closure(object * o) {
    if (!m_allow_closures) {
        throw exception("Closures cannot be compacted (unless explicitly calling "
                        "`CompactedRegion.save (allowClosures := true)`). One possible cause of this error is "
                        "trying to store a function in a persistent environment extension.");
    }
    unsigned n = lean_closure_num_fixed(o);
    size_t base = m_tmp.size();
    m_tmp.resize(base + n);
    for (unsigned i = 0; i < n; i++) {
        object_offset c = to_offset(lean_closure_arg_cptr(o)[i]);
        m_tmp[base + i] = c;
    }
    object * r = copy_object(o);
    for (unsigned i = 0; i < n; i++)
        lean_closure_arg_cptr(r)[i] = m_tmp[base + i];
    m_tmp.resize(base);
    // Record the buffer-relative offset of `r`'s `m_fun` field so the reader can patch
    // closure fn pointers on load without scanning the compacted region.
    size_t fn_field_off = reinterpret_cast<char *>(&lean_to_closure(r)->m_fun)
                          - reinterpret_cast<char *>(m_begin);
    m_closure_offsets.push_back(fn_field_off);
    return save(o, r);
}

object_offset object_compactor::insert_promise(object * o) {
    object_offset c = to_offset((object *)lean_to_promise(o)->m_result);
    size_t sz = sizeof(lean_promise_object);
    object * r = copy_object(o, sz);
    lean_to_promise(r)->m_result = (lean_task_object *)c;
    return save_max_sharing(o, r, sz);
}

object_offset object_compactor::insert_mpz(object * o) {
#ifdef LEAN_USE_GMP
    size_t nlimbs = mpz_size(to_mpz(o)->m_value.m_val);
    size_t data_sz = lean_usize_mul_checked(sizeof(mp_limb_t), nlimbs);
    size_t sz = lean_usize_add_checked(sizeof(mpz_object), data_sz);
    mpz_object * new_o = (mpz_object *)alloc(sz);
    memcpy((void*)new_o, to_mpz(o), sizeof(mpz_object));
    lean_set_non_heap_header((lean_object*)new_o, sz, LeanMPZ, 0);
    __mpz_struct & m = new_o->m_value.m_val[0];
    // we assume the limb array is the only indirection in an `__mpz_struct` and everything else can be bitcopied
    void * data = reinterpret_cast<char*>(new_o) + sizeof(mpz_object);
    memcpy(data, m._mp_d, data_sz);
    m._mp_d = reinterpret_cast<mp_limb_t *>(reinterpret_cast<char *>(data) - reinterpret_cast<char *>(m_begin) + reinterpret_cast<ptrdiff_t>(m_base_addr));
    m._mp_alloc = nlimbs;
    return save_max_sharing_mpz(o, (lean_object*)new_o, m._mp_size < 0, data, data_sz);
#else
    size_t data_sz = lean_usize_mul_checked(sizeof(mpn_digit), to_mpz(o)->m_value.m_size);
    size_t sz      = lean_usize_add_checked(sizeof(mpz_object), data_sz);
    mpz_object * new_o = (mpz_object *)alloc(sz);
    // Manually copy the `mpz_object` to ensure `mpz` struct padding is left as
    // zero as prepared by `object_compactor::alloc`. `memcpy` would copy the
    // padding and lead to non-deterministic outputs.
    new_o->m_header = to_mpz(o)->m_header;
    new_o->m_value.m_sign = to_mpz(o)->m_value.m_sign;
    new_o->m_value.m_size = to_mpz(o)->m_value.m_size;
    lean_set_non_heap_header((lean_object*)new_o, sz, LeanMPZ, 0);
    void * data = reinterpret_cast<char*>(new_o) + sizeof(mpz_object);
    memcpy(data, to_mpz(o)->m_value.m_digits, data_sz);
    new_o->m_value.m_digits = reinterpret_cast<mpn_digit *>(reinterpret_cast<char *>(data) - reinterpret_cast<char *>(m_begin) + reinterpret_cast<ptrdiff_t>(m_base_addr));
    return save_max_sharing_mpz(o, (lean_object*)new_o, new_o->m_value.m_sign, data, data_sz);
#endif
}

#ifdef LEAN_TAG_COUNTERS

static size_t g_tag_counters[256];

struct tag_counter_manager {
    static void display_kind(char const * msg, unsigned k) {
        if (g_tag_counters[k] != 0)
            std::cout << msg << " " << g_tag_counters[k] << "\n";
    }

    tag_counter_manager() {
        for (unsigned i = 0; i < 256; i++) g_tag_counters[i] = 0;
    }

    ~tag_counter_manager() {
        display_kind("#closure:  ", LeanClosure);
        display_kind("#array:    ", LeanArray);
        display_kind("#sarray:   ", LeanStructArray);
        display_kind("#scarray:  ", LeanScalarArray);
        display_kind("#string:   ", LeanString);
        display_kind("#mpz:      ", LeanMPZ);
        display_kind("#thunk:    ", LeanThunk);
        display_kind("#task:     ", LeanTask);
        display_kind("#promise:  ", LeanPromise);
        display_kind("#ref:      ", LeanRef);
        display_kind("#external: ", LeanExternal);

        size_t num_ctors = 0;
        for (unsigned i = 0; i <= LeanMaxCtorTag; i++)
            num_ctors += g_tag_counters[i];
        std::cout << "#ctors:     " << num_ctors << "\n";
    }
};

tag_counter_manager g_tag_counter_manager;

#endif

void object_compactor::operator()(object * o) {
    lean_assert(m_tmp.empty());
    // Allocate the root-address slot first (see below). We store an offset rather
    // than a pointer because `m_begin` may be reallocated while compacting `o`.
    size_t root_offset =
      static_cast<char *>(alloc(sizeof(object_offset))) - static_cast<char *>(m_begin);
    object_offset off = to_offset(o);
    object_offset * root = reinterpret_cast<object_offset *>(static_cast<char *>(m_begin) + root_offset);
    *root = off;
}

region_reader::region_reader(size_t sz, void * data, void * base_addr,
                             std::vector<region_view> dep_regions,
                             std::vector<std::pair<size_t, ptrdiff_t>> lib_relocs,
                             std::vector<size_t> closure_offsets):
    m_size(sz),
    m_base_addr(base_addr),
    m_begin(data),
    m_next(data),
    m_end(static_cast<char*>(data)+sz),
    m_dep_regions(std::move(dep_regions)),
    m_lib_relocs(std::move(lib_relocs)),
    m_closure_offsets(std::move(closure_offsets)) {
    // Sort + overlap validation are deferred to `sort_and_validate_dep_regions()`: needed only
    // before the fixup walk; the fast path in `read()` skips both. Doing them eagerly here was
    // an O(N log N) per construction over a `dep_regions` array that grows linearly across
    // successive `CompactedRegion.read` calls (e.g. `--incr-load` chaining 9000+ dep oleans).
}

void region_reader::sort_and_validate_dep_regions() {
    // Sort dep regions by `base_addr` for binary search in `fix_object_ptr`
    std::sort(m_dep_regions.begin(), m_dep_regions.end(),
              [](region_view const & a, region_view const & b) { return a.base_addr < b.base_addr; });
    // Reject overlapping saved address ranges: `fix_object_ptr` resolves cross-region pointers
    // by binary-searching `base_addr`s, and would silently translate via the wrong region if
    // two deps overlap (or if a dep overlaps our own range). This should not happen with regular
    // .olean use as we use only use `read`'s `prev` instead of `dep_regions` there.
    for (size_t i = 1; i < m_dep_regions.size(); i++) {
        region_view const & prev = m_dep_regions[i - 1];
        region_view const & curr = m_dep_regions[i];
        if (reinterpret_cast<size_t>(prev.base_addr) + prev.size
                > reinterpret_cast<size_t>(curr.base_addr)) {
            throw exception("region_reader: dep regions have overlapping `base_addr` ranges");
        }
    }
    size_t self_base = reinterpret_cast<size_t>(m_base_addr);
    size_t self_end = self_base + m_size;
    for (region_view const & dep : m_dep_regions) {
        size_t dep_base = reinterpret_cast<size_t>(dep.base_addr);
        size_t dep_end = dep_base + dep.size;
        if (self_base < dep_end && dep_base < self_end) {
            throw exception("region_reader: own region overlaps a dep region's `base_addr` range");
        }
    }
}


size_t region_reader::mpz_num_limbs(mpz_object const * o) {
#ifdef LEAN_USE_GMP
    return mpz_size(o->m_value.m_val);
#else
    return o->m_value.m_size;
#endif
}

void region_reader::require(size_t n) const {
    if (remaining() < n) throw exception("region_reader: object exceeds its region");
}

inline object * region_reader::fix_object_ptr(object * o) {
    if (lean_is_scalar(o)) return o;
    size_t addr = reinterpret_cast<size_t>(o);
    size_t self_base = reinterpret_cast<size_t>(m_base_addr);
    // Check own region first (most common case)
    if (addr >= self_base && addr < self_base + m_size) {
        return reinterpret_cast<object*>(static_cast<char*>(m_begin) + (addr - self_base));
    }
    // Binary search dep regions (sorted by `base_addr`)
    char * addr_ptr = reinterpret_cast<char *>(addr);
    // Find the first region whose base_addr > addr, then step back
    std::vector<region_view>::iterator upper = std::upper_bound(
        m_dep_regions.begin(), m_dep_regions.end(), addr_ptr,
        [](char * a, region_view const & r) { return a < static_cast<char *>(r.base_addr); });
    if (upper != m_dep_regions.begin()) {
        region_view const & dep = *(upper - 1);
        size_t dep_base = reinterpret_cast<size_t>(dep.base_addr);
        if (addr < dep_base + dep.size) {
            return reinterpret_cast<object*>(static_cast<char*>(dep.begin) + (addr - dep_base));
        }
    }
    if (m_check_bounds) throw exception("region_reader: pointer outside its region");
    lean_unreachable();
}

inline void region_reader::move(size_t d) {
    lean_assert(m_next < m_end);
    size_t rem = d % sizeof(void*);
    if (rem != 0)
        d = d + sizeof(void*) - rem;
    if (m_check_bounds && d > remaining())
        throw exception("region_reader: object exceeds its region");
    m_next = static_cast<char*>(m_next) + d;
}

inline void region_reader::move(object * o) {
    return move(lean_object_byte_size(o));
}

inline void region_reader::fix_constructor(object * o) {
    lean_assert(!lean_has_rc(o));
    object ** it  = lean_ctor_obj_cptr(o);
    object ** end = it + lean_ctor_num_objs(o);
    for (; it != end; it++) {
        *it = fix_object_ptr(*it);
    }
    lean_assert(lean_object_byte_size(o) < 4192);
    move(o);
}

inline void region_reader::fix_array(object * o) {
    object ** it  = lean_array_cptr(o);
    object ** end = it + lean_array_size(o);
    for (; it != end; it++) {
        *it = fix_object_ptr(*it);
    }
    move(o);
}

inline void region_reader::fix_thunk(object * o) {
    lean_to_thunk(o)->m_value = fix_object_ptr(lean_to_thunk(o)->m_value);
    move(sizeof(lean_thunk_object));
}

inline void region_reader::fix_ref(object * o) {
    lean_to_ref(o)->m_value = fix_object_ptr(lean_to_ref(o)->m_value);
    move(sizeof(lean_ref_object));
}

inline void region_reader::fix_task(object * o) {
    lean_to_task(o)->m_value = fix_object_ptr(lean_to_task(o)->m_value);
    move(sizeof(lean_task_object));
}

inline void region_reader::fix_promise(object * o) {
    lean_to_promise(o)->m_result = (lean_task_object *)fix_object_ptr((lean_object *)lean_to_promise(o)->m_result);
    move(sizeof(lean_promise_object));
}

void region_reader::fix_mpz(object * o) {
#ifdef LEAN_USE_GMP
    __mpz_struct & m = to_mpz(o)->m_value.m_val[0];
    m._mp_d = reinterpret_cast<mp_limb_t *>(static_cast<char *>(m_begin) + reinterpret_cast<size_t>(m._mp_d) - reinterpret_cast<size_t>(m_base_addr));
    move(sizeof(mpz_object) + sizeof(mp_limb_t) * mpz_size(to_mpz(o)->m_value.m_val));
#else
    to_mpz(o)->m_value.m_digits = reinterpret_cast<mpn_digit*>(reinterpret_cast<char*>(o) + sizeof(mpz_object));
    move(sizeof(mpz_object) + sizeof(mpn_digit) * to_mpz(o)->m_value.m_size);
#endif
}

void region_reader::fix_closure(object * o) {
    // Fix captured object pointers. The closure's `m_fun` is relocated separately
    // via `m_closure_offsets` before the walk runs.
    object ** it = lean_closure_arg_cptr(o);
    object ** end = it + lean_closure_num_fixed(o);
    for (; it != end; it++)
        *it = fix_object_ptr(*it);
    move(o);
}

// Bounds-checked walk for the pack writer: every object header and every advertised size is
// required to fit its region before a field is read. It runs only when `check_bounds` is set, so
// the normal loader keeps the fast path (and the slow path's behaviour) unchanged.
object * region_reader::read_checked() {
    sort_and_validate_dep_regions();
    require(sizeof(object_offset));
    object * root = fix_object_ptr(*static_cast<object_offset *>(m_next));
    move(sizeof(object_offset));
    while (m_next < m_end) {
        require(sizeof(lean_object));
        object * curr = reinterpret_cast<object*>(m_next);
        uint8 tag = lean_ptr_tag(curr);
        if (tag <= LeanMaxCtorTag) {
            require(sizeof(lean_ctor_object));
            unsigned n = lean_ctor_num_objs(curr);
            size_t rem = remaining(), hdr = sizeof(lean_ctor_object), sz = curr->m_cs_sz;
            if (sz == 0 || sz < hdr || sz > rem ||
                n > (sz - hdr) / sizeof(object *) || n > (rem - hdr) / sizeof(object *))
                throw exception("region_reader: constructor exceeds its region");
            object ** it = lean_ctor_obj_cptr(curr);
            for (unsigned i = 0; i < n; i++) it[i] = fix_object_ptr(it[i]);
            move(sz);
            continue;
        }
        switch (tag) {
        case LeanClosure: {
            require(sizeof(lean_closure_object));
            size_t n = lean_closure_num_fixed(curr), rem = remaining(), hdr = sizeof(lean_closure_object);
            if (n > (rem - hdr) / sizeof(object *))
                throw exception("region_reader: closure exceeds its region");
            object ** it = lean_closure_arg_cptr(curr);
            for (size_t i = 0; i < n; i++) it[i] = fix_object_ptr(it[i]);
            move(hdr + n * sizeof(object *));
            break;
        }
        case LeanArray: {
            require(sizeof(lean_array_object));
            size_t n = lean_array_size(curr), cap = lean_array_capacity(curr);
            size_t rem = remaining(), hdr = sizeof(lean_array_object);
            if (n > cap || cap > (rem - hdr) / sizeof(object *))
                throw exception("region_reader: array exceeds its region");
            object ** it = lean_array_cptr(curr);
            for (size_t i = 0; i < n; i++) it[i] = fix_object_ptr(it[i]);
            move(hdr + cap * sizeof(object *));
            break;
        }
        case LeanScalarArray: {
            require(sizeof(lean_sarray_object));
            unsigned elem = lean_ptr_other(curr) & ~LEAN_LINEAR_MARK_MASK;
            size_t n = lean_sarray_size(curr), cap = lean_sarray_capacity(curr);
            size_t rem = remaining(), hdr = sizeof(lean_sarray_object);
            if (n > cap) throw exception("region_reader: scalar array exceeds its region");
            if (elem == 0) {
                if (n != 0 || cap != 0) throw exception("region_reader: scalar array exceeds its region");
                move(hdr);
            } else {
                if (cap > (rem - hdr) / elem) throw exception("region_reader: scalar array exceeds its region");
                move(hdr + cap * elem);
            }
            break;
        }
        case LeanString: {
            require(sizeof(lean_string_object));
            size_t n = lean_string_size(curr), cap = lean_string_capacity(curr), len = lean_string_len(curr);
            size_t rem = remaining(), hdr = sizeof(lean_string_object);
            if (n > cap || len > n || cap > rem - hdr)
                throw exception("region_reader: string exceeds its region");
            move(hdr + cap);
            break;
        }
        case LeanMPZ: {
            require(sizeof(mpz_object));
            size_t rem = remaining(), hdr = sizeof(mpz_object);
#ifdef LEAN_USE_GMP
            size_t digits = mpz_size(to_mpz(curr)->m_value.m_val);
            size_t limb = sizeof(mp_limb_t);
            if (digits > (rem - hdr) / limb) throw exception("region_reader: bignum exceeds its region");
            __mpz_struct & m = to_mpz(curr)->m_value.m_val[0];
            size_t base = reinterpret_cast<size_t>(m_base_addr);
            size_t addr = reinterpret_cast<size_t>(m._mp_d);
            if (addr < base || addr - base > m_size || digits * limb > m_size - (addr - base))
                throw exception("region_reader: bignum digits outside its region");
            m._mp_d = reinterpret_cast<mp_limb_t *>(static_cast<char *>(m_begin) + (addr - base));
            move(hdr + digits * limb);
#else
            size_t digits = to_mpz(curr)->m_value.m_size;
            size_t limb = sizeof(mpn_digit);
            if (digits > (rem - hdr) / limb) throw exception("region_reader: bignum exceeds its region");
            to_mpz(curr)->m_value.m_digits = reinterpret_cast<mpn_digit*>(reinterpret_cast<char*>(curr) + hdr);
            move(hdr + digits * limb);
#endif
            break;
        }
        case LeanThunk:
            require(sizeof(lean_thunk_object));
            lean_to_thunk(curr)->m_value = fix_object_ptr(lean_to_thunk(curr)->m_value);
            move(sizeof(lean_thunk_object));
            break;
        case LeanRef:
            require(sizeof(lean_ref_object));
            lean_to_ref(curr)->m_value = fix_object_ptr(lean_to_ref(curr)->m_value);
            move(sizeof(lean_ref_object));
            break;
        case LeanTask:
            require(sizeof(lean_task_object));
            lean_to_task(curr)->m_value = fix_object_ptr(lean_to_task(curr)->m_value);
            move(sizeof(lean_task_object));
            break;
        case LeanPromise:
            require(sizeof(lean_promise_object));
            lean_to_promise(curr)->m_result = (lean_task_object *)fix_object_ptr((lean_object *)lean_to_promise(curr)->m_result);
            move(sizeof(lean_promise_object));
            break;
        default:
            throw exception("region_reader: unsupported object tag");
        }
    }
    if (m_next != m_end) throw exception("region_reader: region has trailing bytes");
    return root;
}

object * region_reader::read() {
    if (m_next == m_end)
        return nullptr; /* all objects have been read */

    // Check if any closure fn ptr relocation is actually needed
    bool needs_fn_reloc = false;
    for (std::pair<size_t, ptrdiff_t> const & reloc : m_lib_relocs) {
        if (reloc.second != 0) { needs_fn_reloc = true; break; }
    }

    // Apply closure fn-pointer relocations directly via the offset list rather than
    // by scanning the compacted region for closure tags.
    if (needs_fn_reloc && !m_closure_offsets.empty()) {
        char * begin = static_cast<char *>(m_begin);
        for (size_t off : m_closure_offsets) {
            void ** fn_field = reinterpret_cast<void **>(begin + off);
            size_t fn = reinterpret_cast<size_t>(*fn_field);
            std::vector<std::pair<size_t, ptrdiff_t>>::const_iterator upper =
                std::upper_bound(m_lib_relocs.begin(), m_lib_relocs.end(), fn,
                    [](size_t addr, std::pair<size_t, ptrdiff_t> const & e) { return addr < e.first; });
            if (upper != m_lib_relocs.begin()) {
                ptrdiff_t delta = (upper - 1)->second;
                if (delta != 0)
                    *fn_field = reinterpret_cast<void *>(static_cast<ptrdiff_t>(fn) + delta);
            }
        }
    }

    if (m_check_bounds) return read_checked();

    if (m_begin == m_base_addr) {
        bool needs_dep_reloc = false;
        for (region_view const & dep : m_dep_regions) {
            if (dep.begin != dep.base_addr) { needs_dep_reloc = true; break; }
        }
        if (!needs_dep_reloc) {
            // Fast path: own pointers and all dep pointers are already correct, so the saved root
            // pointer needs no fixup and the structural walk can be skipped entirely. This also
            // lets us avoid sorting and validating `m_dep_regions` (the dominant cost when chaining
            // many dep oleans into a single `region_reader`).
            object * root = m_root ? m_root : *static_cast<object_offset *>(m_next);
            m_end = m_next;
            return root;
        }
    }

    // Slow path: dep-region fixup needed. Sort and validate dep regions now.
    sort_and_validate_dep_regions();
    object * root = fix_object_ptr(*static_cast<object_offset *>(m_next));
    move(sizeof(object_offset));

    while (m_next < m_end) {
        object * curr = reinterpret_cast<object*>(m_next);
        uint8_t tag = lean_ptr_tag(curr);
        if (tag <= LeanMaxCtorTag) {
            fix_constructor(curr);
        } else {
            switch (tag) {
            case LeanClosure:         fix_closure(curr); break;
            case LeanArray:           fix_array(curr); break;
            case LeanScalarArray:     move(lean_sarray_byte_size(curr)); break;
            case LeanString:          move(lean_string_byte_size(curr)); break;
            case LeanMPZ:             fix_mpz(curr); break;
            case LeanThunk:           fix_thunk(curr); break;
            case LeanRef:             fix_ref(curr); break;
            case LeanTask:            fix_task(curr); break;
            case LeanPromise:         fix_promise(curr); break;
            case LeanExternal:        lean_unreachable();
            default:                  lean_unreachable();
            }
        }
    }
    return root;
}

}
