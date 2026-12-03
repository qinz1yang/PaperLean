# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Tests that what a package's code can reach of a library it is linked against that is interpreted all the same
# (`ModuleNativeData.interpretOnly`: it can reach a closed term that panics, which native code evaluates once
# per process and the interpreter once per run) is interpreted too when only the importer is prepared again:
# - the dependency's library kept (`paperlean prepare b` after b changed),
# - the dependency's library an entry of the cache (`paperlean prepare` after b changed, a not),
# - and that an importer whose dependency's manifest cannot be read gets no native code.
# The analysis does not evaluate the dependency's constants then: it reads the dependency's manifest, through
# the cache's root. Each time, repeated evaluations print what official Lean v4.36.0 prints (once per
# evaluation). Workspace: root requires b, which requires a.
# (`CC` and `CXX` are unset: with them, as in the pinned Nix shell, `paperlean prepare` rightly builds no native
# code, "its compiler or environment has unbound native inputs".)
unset CC CXX
OFFICIAL=${OFFICIAL_LEAN_TOOLCHAIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0}
[ -x "$OFFICIAL/bin/lean" ] || fail "official Lean v4.36.0 is not at $OFFICIAL (set OFFICIAL_LEAN_TOOLCHAIN to where it is)"
TOP="$(cd "$TMP_DIR" && pwd -P)"
mkdir -p "$TOP/a" "$TOP/b" "$TOP/ws/Root"
printf 'name = "a"\ndefaultTargets = ["A"]\n[[lean_lib]]\nname = "A"\n' > "$TOP/a/lakefile.toml"
printf 'name = "b"\ndefaultTargets = ["B"]\n[[require]]\nname = "a"\npath = "../a"\n[[lean_lib]]\nname = "B"\n' > "$TOP/b/lakefile.toml"
printf 'name = "root"\ndefaultTargets = ["Root"]\n[[require]]\nname = "b"\npath = "../b"\n[[lean_lib]]\nname = "Root"\n' > "$TOP/ws/lakefile.toml"
printf 'def inFunction (n : Nat) : Nat := n + "y".toNat!\ndef aPure (n : Nat) : Nat := n + 1\n' > "$TOP/a/A.lean"
echo 'import Root.Main' > "$TOP/ws/Root.lean"
# version <k>: b with k callers of `inFunction` (each a new declaration of b), the root evaluating each twice
version() {
  { echo 'import A'; echo 'def bPure (n : Nat) : Nat := aPure n + 3'
    for i in $(seq 1 "$1"); do echo "def use$i (n : Nat) : Nat := inFunction (n + $i) * 2"; done; } > "$TOP/b/B.lean"
  { echo 'import B'; echo '#eval bPure 1'
    for i in $(seq 1 "$1"); do echo "#eval use$i 1"; echo "#eval use$i 2"; done; } > "$TOP/ws/Root/Main.lean"
}
# compare <label> <PANICs>: with the prepared data (native code where it may be used), the file prints what official
# Lean v4.36.0 prints on the same `.olean` files, with a PANIC per evaluation
compare() {
  capture env LEAN_BACKTRACE=0 PAPERLEAN_IMPORT_TIMING=1 PAPERLEAN_ACCELERATE=1 lake lean Root/Main.lean
  grep -v '^paperlean-' "$CAPTURED.out.produced" > "$TOP/pl.out" || true
  local used; used=$(grep -o 'paperlean-timing native libs=[0-9]* modules=[0-9]*' "$CAPTURED.out.produced" | head -1)
  capture env LEAN_BACKTRACE=0 LEAN_PATH="$TOP/a/.lake/build/lib/lean:$TOP/b/.lake/build/lib/lean:$TOP/ws/.lake/build/lib/lean" \
    "$OFFICIAL/bin/lean" Root/Main.lean
  $DIFF -- "$CAPTURED.out.produced" "$TOP/pl.out" || fail "$1: the output differs from official Lean v4.36.0's"
  [ "$(grep -c PANIC "$TOP/pl.out")" = "$2" ] || fail "$1: $(grep -c PANIC "$TOP/pl.out") PANICs, not $2"
  echo "$1: same output as official Lean, $2 PANICs; $used"
  USED=$used
}
manifest_of_a() { grep -o '"prepared/[^"]*/native/[^"/]*/a\.paperlean"' .lake/paperlean/env.json | head -1 | tr -d '"'; }

cd "$TOP/ws"
version 1
run lake build
capture lake paperlean prepare -j 2
check_out_contains "interpreted all the same: they can reach a closed term that panics (1 found)"
compare "both prepared" 2
case "$USED" in *"libs=2 "*) ;; *) fail "both libraries should be used ($USED)" ;; esac

# 1. b changed, prepared alone: a's library is kept, b's is built; nothing of a is evaluated
version 2
run lake build
capture lake paperlean prepare b -j 2
check_out_contains "Compiling the native library of b"
! grep -q "Compiling the native library of a" "$CAPTURED.out.produced" || fail "a's library was built again"
check_out_contains "interpreted all the same: they can reach a closed term that panics (0 found)"
compare "a kept, b prepared again" 4
case "$USED" in *"libs=2 "*) ;; *) fail "both libraries should be used ($USED)" ;; esac

# 2. b changed, all prepared: a's library comes from the cache (an entry of the same files), b's is built
version 3
run lake build
capture lake paperlean prepare -j 2
check_out_matches "^  a: .*\(from the cache\)"
check_out_contains "Compiling the native library of b"
check_out_contains "(0 found)"
compare "a from the cache, b prepared again" 6
case "$USED" in *"libs=2 "*) ;; *) fail "both libraries should be used ($USED)" ;; esac

# 3. a's manifest cannot be read when b is prepared (its entry's files unchanged: an `open` of it fails, in
# `prepare` only): b's modules get no native code, a's are used as before. (The library takes `LD_PRELOAD` out of the
# environment as it loads: `prepare` rightly builds no native code where the environment has it, an unbound native
# input, "its compiler or environment has unbound native inputs"; the refusal stays in this process.)
[ -n "$(manifest_of_a)" ] || fail "no manifest of a in env.json"
cat > "$TOP/nomanifest.c" <<'END'
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <stdarg.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
/* An `open` of a path that contains $NOMANIFEST_DIR and ends in $NOMANIFEST_SUFFIX fails with EACCES, noted in
   $NOMANIFEST_LOG; every other `open` is the real one. */
__attribute__((constructor)) static void hide(void) { unsetenv("LD_PRELOAD"); }
typedef int (*open_t)(const char *, int, ...);
typedef int (*openat_t)(int, const char *, int, ...);
static int refused(const char * p) {
  const char * dir = getenv("NOMANIFEST_DIR"), * suf = getenv("NOMANIFEST_SUFFIX");
  if (!dir || !suf || !p || !strstr(p, dir)) return 0;
  size_t n = strlen(p), m = strlen(suf);
  if (n < m || strcmp(p + n - m, suf) != 0) return 0;
  const char * log = getenv("NOMANIFEST_LOG");
  static open_t real;
  if (!real) real = (open_t)dlsym(RTLD_NEXT, "open");
  if (log) { int l = real(log, O_WRONLY | O_CREAT | O_APPEND, 0644); if (l >= 0) { (void)!write(l, "x", 1); close(l); } }
  return 1;
}
#define OPEN(fn) int fn(const char * p, int flags, ...) { \
    int mode = 0; if (flags & O_CREAT) { va_list a; va_start(a, flags); mode = va_arg(a, int); va_end(a); } \
    if (refused(p)) { errno = EACCES; return -1; } \
    static open_t next; if (!next) next = (open_t)dlsym(RTLD_NEXT, #fn); return next(p, flags, mode); }
#define OPENAT(fn) int fn(int d, const char * p, int flags, ...) { \
    int mode = 0; if (flags & O_CREAT) { va_list a; va_start(a, flags); mode = va_arg(a, int); va_end(a); } \
    if (refused(p)) { errno = EACCES; return -1; } \
    static openat_t next; if (!next) next = (openat_t)dlsym(RTLD_NEXT, #fn); return next(d, p, flags, mode); }
OPEN(open) OPEN(open64) OPENAT(openat) OPENAT(openat64)
END
preload_cc "$TOP/nomanifest.so" "$TOP/nomanifest.c"
version 4
run lake build
capture env LD_PRELOAD="$TOP/nomanifest.so" NOMANIFEST_DIR=/native/ NOMANIFEST_SUFFIX=/a.paperlean \
  NOMANIFEST_LOG="$TOP/nomanifest.log" lake paperlean prepare b -j 2
[ -s "$TOP/nomanifest.log" ] || fail "prepare did not try to read a's manifest"
! grep -q "unbound native inputs" "$CAPTURED.out.produced" || fail "prepare saw the fault's LD_PRELOAD: $(cat "$CAPTURED.out.produced")"
check_out_contains "the manifest of a's native library cannot be read"
compare "a's manifest unreadable when b was prepared" 8
case "$USED" in *"modules=1"*) ;; *) fail "only a's module should be native ($USED)" ;; esac
