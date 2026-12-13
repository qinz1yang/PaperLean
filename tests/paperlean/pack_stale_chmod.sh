# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Tests stale and concurrently modified olean packs for 3-part `module` files (`.olean`,
# `.olean.server`, `.olean.private`, `.ir.sig`, `.ir`):
# 1. `findOLean` root cache does not retain a string pointer into a freed `CompactedRegion`.
# 2. Fast-import fallback after ctime-only chmod, read-only files, read-only dirs, and both
#    never crashes even when unpacked modules or IR regions were loaded before fallback.
# 3. `loadIR` does not mix packed `.olean` with disk `.ir` when the packed IR chain is stale.
# 4. Partial staleness (only `.olean.private` or `.ir`), deleted parts, replaced modules,
#    directory aliases, and concurrent mode changes while `lean` runs never crash or split chains.

case "$(uname -s)" in Linux|Darwin) ;; *) return 0 ;; esac

cd "$TMP_DIR"
unset ELAN_TOOLCHAIN LEAN_PATH LEAN_IMPORT_IMAGE LEAN_OLEAN_PACK PAPERLEAN_IMPORT PAPERLEAN_NATIVE_LIBS PAPERLEAN_DATA
ROOT="$(pwd -P)"

mkdir -p "$ROOT/src/Dep" "$ROOT/src/App" "$ROOT/dep_lib/Dep" "$ROOT/app_lib/App" "$ROOT/v2_lib/Dep" "$ROOT/out"

cat > "$ROOT/src/Dep/Base.lean" <<'END'
module
public section
@[expose] def depBaseVal : Nat := 41
theorem depBaseThm : depBaseVal = 41 := rfl
end
END

cat > "$ROOT/src/Dep.lean" <<'END'
module
public import Dep.Base
public section
@[expose] def depVal : Nat := depBaseVal + 1
theorem depThm : depVal = 42 := rfl
end
END

cat > "$ROOT/src/DepV2.lean" <<'END'
module
public import Dep.Base
public section
@[expose] def depVal : Nat := depBaseVal + 100
@[expose] def depOnlyV2 : Nat := 999
end
END

# Unpacked local module that imports `Dep` (stores `Name` "Dep" inside App/Mid.olean's region).
cat > "$ROOT/src/App/Mid.lean" <<'END'
module
public import Dep
public section
@[expose] def midVal : Nat := depVal + 1
end
END

cat > "$ROOT/src/App/Consumer.lean" <<'END'
module
public import App.Mid
public import Dep
public section
theorem consumerThm : midVal + depVal = 85 := rfl
end
END

cat > "$ROOT/src/App/MetaConsumer.lean" <<'END'
module
public meta import Dep
public section
theorem metaConsumerThm : depVal = 42 := rfl
end
END

cat > "$ROOT/pack.lean" <<'END'
import Lean.PaperLean.OLeanPack
def main (args : List String) : IO Unit := do
  let n ← Lean.PaperLean.OLeanPack.create #[args[1]!] args[0]!
  IO.println s!"packed: {n}"
END

# Compile Dep.Base, Dep, DepV2, and App.Mid as 3-part `module` files (generating .olean/.server/.private/.ir.sig/.ir).
compile_mod() {
  local src=$1 outbase=$2 mod=$3 pkg=$4 lp=$5
  local setup="{\"plugins\":[],\"package\":\"$pkg\",\"options\":{},\"name\":\"$mod\",\"isModule\":true,\"importArts\":{},\"dynlibs\":[]}"
  mkdir -p "$(dirname "$outbase")"
  LEAN_PATH="$lp" lean "$src" -o "${outbase}.olean" -i "${outbase}.ilean" --setup /dev/stdin --json <<<"$setup" \
    || fail "failed to compile $mod"
}

compile_mod "$ROOT/src/Dep/Base.lean" "$ROOT/dep_lib/Dep/Base" "Dep.Base" "dep" "$ROOT/dep_lib"
compile_mod "$ROOT/src/Dep.lean" "$ROOT/dep_lib/Dep" "Dep" "dep" "$ROOT/dep_lib"
cp "$ROOT/dep_lib/Dep/Base."* "$ROOT/v2_lib/Dep/"
compile_mod "$ROOT/src/DepV2.lean" "$ROOT/v2_lib/Dep" "Dep" "dep" "$ROOT/v2_lib"
compile_mod "$ROOT/src/App/Mid.lean" "$ROOT/app_lib/App/Mid" "App.Mid" "app" "$ROOT/dep_lib:$ROOT/app_lib"

for ext in .olean .olean.server .olean.private .ir.sig .ir; do
  [ -f "$ROOT/dep_lib/Dep${ext}" ] || fail "missing Dep${ext}"
done

# 1. Direct `findOLean` + `CompactedRegion.free` UAF check:
#    `App/Mid.olean`'s `imports` holds `Name` `Dep` inside its mmap'd CompactedRegion.
#    Calling `findOLean` with that region-backed `Name`, freeing the region (munmap), and then
#    calling `findOLean` again with a fresh `Name` (`Dep` and `Other`) must not segfault.
cat > "$ROOT/probe_findolean.lean" <<'END'
import Lean
open Lean
@[noinline]
def lookupFromRegion (midOlean : System.FilePath) : IO (System.FilePath × CompactedRegion) := do
  let (md, reg) ← unsafe CompactedRegion.read (α := ModuleData) midOlean #[]
  let some imp := md.imports.find? (·.module == `Dep) | throw <| IO.userError "Dep import missing"
  let p1 ← findOLean imp.module
  let _ ← findOLean `Dep.Base
  return (p1, reg)
def main (args : List String) : IO Unit := do
  let [midOlean] := args | throw <| IO.userError "usage"
  initSearchPath (← findSysroot)
  let (p1, reg) ← lookupFromRegion midOlean
  unsafe reg.free
  -- Lookup with a fresh heap `Name` whose string differs in pointer identity from `imp.module`
  -- so `Name.beq` compares against the cached key's string bytes.
  let freshDep := Name.mkSimple ("D" ++ "ep")
  let p2 ← findOLean freshDep
  if p1 != p2 then throw <| IO.userError s!"path mismatch: {p1} vs {p2}"
  IO.println "findOLean-uaf-ok"
END
capture env LEAN_PATH="$ROOT/dep_lib:$ROOT/app_lib" lean --run "$ROOT/probe_findolean.lean" "$ROOT/app_lib/App/Mid.olean"
check_out_contains "findOLean-uaf-ok"

# Pack `dep_lib` (10 files: Dep.Base and Dep, 5 parts each).
capture lean --run "$ROOT/pack.lean" "$ROOT/dep.paperlean" "$ROOT/dep_lib"
check_out_contains "packed: 10"

# Helper to compile Consumer and MetaConsumer with LEAN_OLEAN_PACK.
run_consumers() {
  local label=$1 lp=$2 extra_env=${3:-}
  local s1='{"plugins":[],"package":"app","options":{},"name":"App.Consumer","isModule":true,"importArts":{},"dynlibs":[]}'
  local s2='{"plugins":[],"package":"app","options":{},"name":"App.MetaConsumer","isModule":true,"importArts":{},"dynlibs":[]}'
  rm -rf "$ROOT/out"; mkdir -p "$ROOT/out"
  env LEAN_PATH="$lp" LEAN_OLEAN_PACK="$ROOT/dep.paperlean" $extra_env \
    lean "$ROOT/src/App/Consumer.lean" -o "$ROOT/out/c.olean" -i "$ROOT/out/c.ilean" --setup /dev/stdin --json <<<"$s1" \
    || fail "$label: App.Consumer failed (exit $?)"
  env LEAN_PATH="$lp" LEAN_OLEAN_PACK="$ROOT/dep.paperlean" $extra_env \
    lean "$ROOT/src/App/MetaConsumer.lean" -o "$ROOT/out/m.olean" -i "$ROOT/out/m.ilean" --setup /dev/stdin --json <<<"$s2" \
    || fail "$label: App.MetaConsumer failed (exit $?)"
}

LP="$ROOT/dep_lib:$ROOT/app_lib"

# Baseline (writable, fresh pack)
run_consumers "baseline-writable" "$LP"

# 2a. Read-only directories ONLY (files untouched -> pack stays fresh)
find "$ROOT/dep_lib" -depth -type d -exec chmod a-w {} +
run_consumers "ro-dirs-only" "$LP"
find "$ROOT/dep_lib" -type d -exec chmod u+w {} +

# 2b. ctime-only change on files (still writable -> pack stale, fallback to disk)
find "$ROOT/dep_lib" -type f -exec chmod u+r {} +
run_consumers "ctime-only" "$LP"
run_consumers "ctime-only-check" "$LP" "PAPERLEAN_IMPORT=check"

# 2c. Read-only files ONLY (dirs writable)
find "$ROOT/dep_lib" -type f -exec chmod a-w {} +
run_consumers "ro-files-only" "$LP"

# 2d. Read-only files + read-only directories (exact chmod a-w order)
find "$ROOT/dep_lib" -depth -type d -exec chmod a-w {} +
run_consumers "ro-all" "$LP"
run_consumers "ro-all-check" "$LP" "PAPERLEAN_IMPORT=check"

# Restore permissions and re-pack fresh
find "$ROOT/dep_lib" -type d -exec chmod u+w {} +
find "$ROOT/dep_lib" -type f -exec chmod u+w {} +
rm -f "$ROOT/dep.paperlean" "$ROOT/id-dep.paperlean"
capture lean --run "$ROOT/pack.lean" "$ROOT/dep.paperlean" "$ROOT/dep_lib"
check_out_contains "packed: 10"

# 3. Partial staleness: ONLY `Dep.ir` has a ctime change (`.olean*` untouched).
#    `loadIR` must NOT silently serve packed `.olean` + disk `.ir`; fast import must fall back
#    so `OLeanPack.stats` sees `not_served > 0` for Dep's IR and `PAPERLEAN_IMPORT=check` passes.
cat > "$ROOT/probe_stats.lean" <<'END'
import Lean
import Lean.PaperLean.OLeanPack
open Lean
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let _ ← importModules #[{ module := `Dep, isMeta := true, isExported := true }] {} (level := .exported)
  let (served, notServed) ← Lean.PaperLean.OLeanPack.stats
  IO.println s!"stats served={served} notServed={notServed}"
END

chmod u+r "$ROOT/dep_lib/Dep.ir"
capture env LEAN_PATH="$LP" LEAN_OLEAN_PACK="$ROOT/dep.paperlean" lean --run "$ROOT/probe_stats.lean"
# With Dep.ir stale, fast import must fall back to importModulesCore, which reads Dep.ir.sig + Dep.ir
# from disk (`notServed >= 2`, never mixing silently on fast import).
OUT_STATS=$(cat "$CAPTURED.out.produced")
echo "$OUT_STATS" | grep -Eq "notServed=[2-9]|notServed=[1-9][0-9]+" \
  || fail "stale Dep.ir did not fall back to disk: $OUT_STATS"
run_consumers "stale-ir-only-check" "$LP" "PAPERLEAN_IMPORT=check"

# Re-pack fresh, then test partial staleness of ONLY `.olean.private`.
rm -f "$ROOT/dep.paperlean" "$ROOT/id-dep.paperlean"
capture lean --run "$ROOT/pack.lean" "$ROOT/dep.paperlean" "$ROOT/dep_lib"
check_out_contains "packed: 10"
chmod u+r "$ROOT/dep_lib/Dep.olean.private"
run_consumers "stale-private-only" "$LP"
run_consumers "stale-private-only-check" "$LP" "PAPERLEAN_IMPORT=check"

# 4. Symlink alias root: partial staleness of `.olean.private` under alias must read all parts from disk.
ln -s "$ROOT/dep_lib" "$ROOT/dep_alias"
LP_ALIAS="$ROOT/dep_alias:$ROOT/app_lib"
run_consumers "alias-stale-private" "$LP_ALIAS"
run_consumers "alias-stale-private-check" "$LP_ALIAS" "PAPERLEAN_IMPORT=check"

# 5. Concurrent mode changes while `lean` runs (both canonical and symlink-alias roots).
rm -f "$ROOT/dep.paperlean" "$ROOT/id-dep.paperlean"
capture lean --run "$ROOT/pack.lean" "$ROOT/dep.paperlean" "$ROOT/dep_lib"
check_out_contains "packed: 10"
(
  for _ in $(seq 1 60); do
    find "$ROOT/dep_lib" -type f -exec chmod a-w {} + 2>/dev/null || true
    find "$ROOT/dep_lib" -type f -exec chmod u+w {} + 2>/dev/null || true
  done
) &
CHMOD_PID=$!
for iter in $(seq 1 12); do
  if [ $((iter % 2)) -eq 0 ]; then
    run_consumers "concurrent-canonical-$iter" "$LP"
  else
    run_consumers "concurrent-alias-$iter" "$LP_ALIAS"
  fi
done
kill "$CHMOD_PID" 2>/dev/null || true
wait "$CHMOD_PID" 2>/dev/null || true
find "$ROOT/dep_lib" -type d -exec chmod u+w {} +
find "$ROOT/dep_lib" -type f -exec chmod u+w {} +

# 5b. Synchronized boundary test (Linux): trigger chmod deterministically right after a specific
# part's `stat` succeeds inside the reader's validation/serving path.
if [ "$(uname -s)" = Linux ]; then
  cat > "$ROOT/chmod_boundary.c" <<'END'
#define _GNU_SOURCE
#include <dlfcn.h>
#include <fcntl.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>

static atomic_int g_fired = 0;

static void maybe_fire(const char *path) {
  if (!path) return;
  const char *suf = getenv("CHMOD_TRIGGER_SUFFIX");
  const char *tgt = getenv("CHMOD_TARGET");
  if (!suf || !tgt || !*suf || !*tgt) return;
  size_t plen = strlen(path), slen = strlen(suf);
  if (plen < slen || strcmp(path + plen - slen, suf) != 0) return;
  if (atomic_exchange(&g_fired, 1) != 0) return;
  int rc = chmod(tgt, 0444);
  const char *log = getenv("CHMOD_LOG");
  if (log && *log) {
    FILE *f = fopen(log, "a");
    if (f) { fprintf(f, "FIRED rc=%d trigger=%s target=%s\n", rc, path, tgt); fclose(f); }
  }
}

#define NEXT(T, N) static T next = NULL; if (!next) next = (T)dlsym(RTLD_NEXT, N);
typedef int (*s_t)(const char *, struct stat *);
typedef int (*xs_t)(int, const char *, struct stat *);
typedef int (*fsat_t)(int, const char *, struct stat *, int);

#ifdef __GLIBC__
int __xstat(int v, const char *p, struct stat *b) { NEXT(xs_t, "__xstat") int r = next(v, p, b); if (r == 0) maybe_fire(p); return r; }
#endif
int stat(const char *p, struct stat *b) { NEXT(s_t, "stat") int r = next(p, b); if (r == 0) maybe_fire(p); return r; }
int fstatat(int d, const char *p, struct stat *b, int f) { NEXT(fsat_t, "fstatat") int r = next(d, p, b, f); if (r == 0) maybe_fire(p); return r; }
END
  preload_cc "$ROOT/chmod_boundary.so" "$ROOT/chmod_boundary.c"

  # Case A: Post-part-0 / pre-part-1 boundary in legacy lookup (`find_literal_pack`):
  # fire chmod on Dep.olean.server right after Dep.olean.private passes part-0 validation.
  chmod u+w "$ROOT/dep_lib/Dep.olean" "$ROOT/dep_lib/Dep.olean.server" "$ROOT/dep_lib/Dep.olean.private"
  rm -f "$ROOT/dep.paperlean" "$ROOT/id-dep.paperlean" "$ROOT/boundary_a.log"
  capture lean --run "$ROOT/pack.lean" "$ROOT/dep.paperlean" "$ROOT/dep_lib"
  check_out_contains "packed: 10"
  s_ba='{"plugins":[],"package":"app","options":{},"name":"App.BoundA","isModule":true,"importArts":{},"dynlibs":[]}'
  env LD_PRELOAD="$ROOT/chmod_boundary.so" \
    CHMOD_TRIGGER_SUFFIX="/Dep.olean.private" \
    CHMOD_TARGET="$ROOT/dep_lib/Dep.olean.server" \
    CHMOD_LOG="$ROOT/boundary_a.log" \
    LEAN_PATH="$LP" LEAN_OLEAN_PACK="$ROOT/dep.paperlean" PAPERLEAN_IMPORT=legacy \
    lean "$ROOT/src/App/Consumer.lean" -o "$ROOT/out/ba.olean" -i "$ROOT/out/ba.ilean" --setup /dev/stdin --json <<<"$s_ba" \
    || fail "synchronized post-part-0 boundary test failed"
  grep -q "^FIRED rc=0 " "$ROOT/boundary_a.log" || fail "boundary A hook did not fire"

  # Case B: Fast-import validator boundary:
  # fire chmod on Dep.olean.private right after Dep.olean is stat'd, forcing fallback mid-import.
  chmod u+w "$ROOT/dep_lib/Dep.olean" "$ROOT/dep_lib/Dep.olean.server" "$ROOT/dep_lib/Dep.olean.private"
  rm -f "$ROOT/dep.paperlean" "$ROOT/id-dep.paperlean" "$ROOT/boundary_b.log"
  capture lean --run "$ROOT/pack.lean" "$ROOT/dep.paperlean" "$ROOT/dep_lib"
  check_out_contains "packed: 10"
  s_bb='{"plugins":[],"package":"app","options":{},"name":"App.BoundB","isModule":true,"importArts":{},"dynlibs":[]}'
  env LD_PRELOAD="$ROOT/chmod_boundary.so" \
    CHMOD_TRIGGER_SUFFIX="/Dep.olean" \
    CHMOD_TARGET="$ROOT/dep_lib/Dep.olean.private" \
    CHMOD_LOG="$ROOT/boundary_b.log" \
    LEAN_PATH="$LP" LEAN_OLEAN_PACK="$ROOT/dep.paperlean" \
    lean "$ROOT/src/App/Consumer.lean" -o "$ROOT/out/bb.olean" -i "$ROOT/out/bb.ilean" --setup /dev/stdin --json <<<"$s_bb" \
    || fail "synchronized fast-import boundary test failed"
  grep -q "^FIRED rc=0 " "$ROOT/boundary_b.log" || fail "boundary B hook did not fire"
  chmod u+w "$ROOT/dep_lib/Dep.olean" "$ROOT/dep_lib/Dep.olean.server" "$ROOT/dep_lib/Dep.olean.private"
fi

# 6. Replaced module (v1 packed, v2 on disk) -> sees v2's `depOnlyV2`, never crashes.
rm -f "$ROOT/dep.paperlean" "$ROOT/id-dep.paperlean"
capture lean --run "$ROOT/pack.lean" "$ROOT/dep.paperlean" "$ROOT/dep_lib"
check_out_contains "packed: 10"
cp "$ROOT/v2_lib/Dep."* "$ROOT/dep_lib/"
cat > "$ROOT/src/App/CheckV2.lean" <<'END'
module
public import Dep
public section
theorem checkV2 : depVal = 141 ∧ depOnlyV2 = 999 := ⟨rfl, rfl⟩
end
END
s_v2='{"plugins":[],"package":"app","options":{},"name":"App.CheckV2","isModule":true,"importArts":{},"dynlibs":[]}'
env LEAN_PATH="$LP" LEAN_OLEAN_PACK="$ROOT/dep.paperlean" PAPERLEAN_IMPORT=check \
  lean "$ROOT/src/App/CheckV2.lean" -o "$ROOT/out/v2.olean" -i "$ROOT/out/v2.ilean" --setup /dev/stdin --json <<<"$s_v2" \
  || fail "replaced module v2 failed"

# 7. Deleted `.olean.private` -> normal Lean error (exit 1), never a crash (signal >= 128).
rm -f "$ROOT/dep_lib/Dep.olean.private"
s_del='{"plugins":[],"package":"app","options":{},"name":"App.CheckDel","isModule":true,"importArts":{},"dynlibs":[]}'
set +e
env LEAN_PATH="$LP" LEAN_OLEAN_PACK="$ROOT/dep.paperlean" \
  lean "$ROOT/src/App/CheckV2.lean" -o "$ROOT/out/del.olean" -i "$ROOT/out/del.ilean" --setup /dev/stdin --json <<<"$s_del" \
  >"$ROOT/out/del.out" 2>"$ROOT/out/del.err"
del_rc=$?
set -e
[ "$del_rc" -eq 1 ] || fail "deleted .olean.private expected exit 1, got $del_rc"

# 8. Preparing with `.lake/packages` already read-only must succeed and build cleanly.
RO_WS="$ROOT/ro_ws"
mkdir -p "$RO_WS/.lake/packages/rodep"
cat > "$RO_WS/.lake/packages/rodep/lakefile.toml" <<'END'
name = "rodep"
defaultTargets = ["RoDep"]
[[lean_lib]]
name = "RoDep"
END
cat > "$RO_WS/.lake/packages/rodep/RoDep.lean" <<'END'
module
public section
@[expose] def roVal : Nat := 77
end
END
(cd "$RO_WS/.lake/packages/rodep" && lake build RoDep >/dev/null)
cat > "$RO_WS/lakefile.toml" <<'END'
name = "roapp"
defaultTargets = ["RoApp"]
[[require]]
name = "rodep"
path = ".lake/packages/rodep"
[[lean_lib]]
name = "RoApp"
END
cat > "$RO_WS/RoApp.lean" <<'END'
module
public import RoDep
public section
theorem roThm : roVal = 77 := rfl
end
END
find "$RO_WS/.lake/packages" -type f -exec chmod a-w {} +
find "$RO_WS/.lake/packages" -depth -type d -exec chmod a-w {} +
(
  cd "$RO_WS"
  export PAPERLEAN_CACHE_DIR="$ROOT/ro_cache"
  lake paperlean prepare || {
    find "$RO_WS/.lake/packages" -type d -exec chmod u+w {} +
    find "$RO_WS/.lake/packages" -type f -exec chmod u+w {} +
    fail "paperlean prepare failed with read-only .lake/packages"
  }
  lake paperlean build || {
    find "$RO_WS/.lake/packages" -type d -exec chmod u+w {} +
    find "$RO_WS/.lake/packages" -type f -exec chmod u+w {} +
    fail "paperlean build failed with read-only .lake/packages"
  }
)
# Restore write permissions so test harness cleanup can remove TMP_DIR.
find "$RO_WS/.lake/packages" -type d -exec chmod u+w {} +
find "$RO_WS/.lake/packages" -type f -exec chmod u+w {} +
