/*
Copyright (c) 2026 PaperLean contributors.
Released under Apache 2.0 license as described in the file LICENSE.
*/
#pragma once
#include <lean/lean.h>
#include <cstdint>
#include <string>
#include <vector>

namespace lean {
// Native libraries of packages (`native_libs.cpp`).

// `addr`, the native code that the interpreter found for `fn` in an environment `env`, unless it lies in
// a native library that PaperLean loaded, or in one it pulled in, and is not the code of that library
// for an imported module of `env` that the library was verified for; then `nullptr`.
void * filter_native_symbol(b_lean_obj_arg env, b_lean_obj_arg fn, void * addr);
// Called before Lean loads a shared library (`Dynlib.load`: `--load-dynlib`, plugins, the dynlibs
// of a module's setup, `Lean.loadDynlib`), whose code may have any package's symbols.
void note_dynlib_load();
// Whether `filter_native_symbol` drops whatever the interpreter can find for `fn`, an imported
// declaration of `env` without an `@[export]` name: `fn` belongs to a package's module whose
// initializer is in such a library, so that the module's symbols, which have the package's prefix,
// are found there or nowhere (Lean's own code has no such symbols, and a library loaded before it
// that had any of the module's code would have its initializer too), and the module's native code
// is not used for `fn`; never after Lean loaded a shared library (`note_dynlib_load`).
bool skip_native_lookup(b_lean_obj_arg env, b_lean_obj_arg fn);
// The module initializer `sym` as `dlsym(RTLD_DEFAULT, sym)` finds it now if the import being
// finalized on this thread found it already when it loaded these libraries; otherwise `nullptr`.
void * found_native_initializer(char const * sym);
// `addr`, the module initializer `sym`, unless it lies in such a library and is not the initializer
// of that library for a module of the import being finalized on this thread that uses its native
// code; then `nullptr`.
void * filter_native_initializer(char const * sym, void * addr);
// Called before the module initializer `sym` that `filter_native_initializer` allowed runs (`lean_run_mod_init_core`);
// if it returns `true`, `end_native_initializer` must be called after it returned. Meanwhile each value that it stores
// for one of the module's regular `[init]` declarations of its phase is made visible by name in the interpreter's table
// (`g_init_globals`) as soon as it is stored, as Lean's interpreter does once an initializer succeeded (`run_init`):
// first value first, to a nested import that a later initializer of the module starts too, and exactly the values
// stored before an initializer that fails. Lean looks a value up there by the declaration's name, whatever module
// declares that name (in a later import, say).
bool begin_native_initializer(char const * sym);
void end_native_initializer();
// Called after Lean's interpreter kept `value` as the first value of the name `decl` (`run_init`: an initializer of an
// environment whose code it interprets). Lean's interpreter looks every constant up there by its name first (`load`),
// so code of the environment whose native code is in use that reads a constant of that name, interpreted as Lean runs
// it, reads `value` from then on, and constants that read it, evaluated afterwards, follow it. Such code is interpreted
// from then on (`shadow_interpreted`): `decl` and every declaration of the native modules that can read it; a module of
// the import being finalized whose native initializers have not started and that has such code is interpreted instead,
// with its importers. Native code that already runs or was obtained before keeps the values it had.
void note_init_value_kept(b_lean_obj_arg decl, lean_object * value);
// Whether `fn` is interpreted since `note_init_value_kept` (also for an entry that an interpreter shared before).
bool shadow_interpreted(b_lean_obj_arg fn);
// Whether `addr` lies in one of the native libraries of packages that PaperLean loaded (whose code Lean itself would
// interpret): the interpreter then keeps a constant read from there for the rest of its run, as it keeps a constant it
// evaluates, and makes a closure of such a function a stub, which decides at each call whether native code is used.
bool package_native_code(void * addr);
}
