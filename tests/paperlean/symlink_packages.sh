# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# End-to-end regressions for symlinked `.lake/packages`:
# 1. Symlinked `.lake/packages` -> real shared dir: prepare, env, status, build, and canonical-vs-symlink
#    LEAN_PATH & --setup importArts all use fast packed imports without rewriting LEAN_PATH.
# 2. Symlinked single package (`.lake/packages/dep` -> real dep dir): prepare, env, build succeed.
# 3. Two workspaces sharing one real dependency folder and one PAPERLEAN_CACHE_DIR reuse cache entries
#    and both build cleanly.
# 4. Retargeted symlink (to v2 with different values): `paperlean env` reports stale (exit 1),
#    `paperlean status` reports changed files, and `lean` falls back cleanly to v2 (never returns v1).
# 5. Dangling symlink: `paperlean env` reports stale (exit 1) and never crashes.
# 6. Plain non-symlinked workspace stays unchanged.

case "$(uname -s)" in Linux|Darwin) ;; *) return 0 ;; esac

cd "$TMP_DIR"
unset PAPERLEAN_DATA PAPERLEAN_DATA_ID LEAN_OLEAN_PACK LEAN_IMPORT_IMAGE PAPERLEAN_NATIVE_LIBS
ROOT="$(pwd -P)"
export PAPERLEAN_CACHE_DIR="$ROOT/shared_cache"

make_dep() {
  local dir=$1 val=$2 extra=$3
  mkdir -p "$dir"
  cat > "$dir/lakefile.toml" <<'END'
name = "sdep"
defaultTargets = ["SDep"]
[[lean_lib]]
name = "SDep"
END
  cat > "$dir/SDep.lean" <<END
module
public section
@[expose] def sdepVal : Nat := $val
$extra
end
END
  (cd "$dir" && lake build SDep >/dev/null)
}

make_ws() {
  local dir=$1 expected=$2
  mkdir -p "$dir"
  cat > "$dir/lakefile.toml" <<'END'
name = "sapp"
defaultTargets = ["SApp"]
[[require]]
name = "sdep"
path = ".lake/packages/sdep"
[[lean_lib]]
name = "SApp"
END
  cat > "$dir/SApp.lean" <<END
module
public import SDep
public section
theorem sappThm : sdepVal = $expected := rfl
end
END
}

mkdir -p "$ROOT/shared_pkgs_v1" "$ROOT/shared_pkgs_v2"
make_dep "$ROOT/shared_pkgs_v1/sdep" 31 ""
make_dep "$ROOT/shared_pkgs_v2/sdep" 99 "@[expose] def sdepV2Only : Nat := 123"

# 1. Workspace 1 with symlinked `.lake/packages`.
make_ws "$ROOT/ws1" 31
mkdir -p "$ROOT/ws1/.lake"
ln -s "$ROOT/shared_pkgs_v1" "$ROOT/ws1/.lake/packages"

cd "$ROOT/ws1"
run lake paperlean prepare --no-native
lake paperlean env --json >"$ROOT/ws1_env.json" || fail "ws1 paperlean env failed"
capture lake paperlean status
check_out_contains "used:"
run lake paperlean build

# Check fast import works BOTH with ws1's symlinked LEAN_PATH AND with canonical LEAN_PATH AND with canonical --setup importArts.
PACK1="$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["LEAN_OLEAN_PACK"])' "$ROOT/ws1_env.json")"
IMG1="$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["LEAN_IMPORT_IMAGE"])' "$ROOT/ws1_env.json")"
LP_SYM="$ROOT/ws1/.lake/packages/sdep/.lake/build/lib/lean"
LP_REAL="$ROOT/shared_pkgs_v1/sdep/.lake/build/lib/lean"

cat > "$ROOT/CheckSym.lean" <<'END'
module
public import SDep
public section
theorem ok : sdepVal = 31 := rfl
end
END
setup_plain='{"plugins":[],"package":"sapp","options":{},"name":"CheckSym","isModule":true,"importArts":{},"dynlibs":[]}'
capture env LEAN_PATH="$LP_SYM" LEAN_OLEAN_PACK="$PACK1" LEAN_IMPORT_IMAGE="$IMG1" \
  PAPERLEAN_IMPORT=check PAPERLEAN_IMPORT_TIMING=1 \
  lean "$ROOT/CheckSym.lean" -o "$ROOT/c1.olean" --setup /dev/stdin <<<"$setup_plain"
check_out_contains "paperlean-timing modules.fast packed="

capture env LEAN_PATH="$LP_REAL" LEAN_OLEAN_PACK="$PACK1" LEAN_IMPORT_IMAGE="$IMG1" \
  PAPERLEAN_IMPORT=check PAPERLEAN_IMPORT_TIMING=1 \
  lean "$ROOT/CheckSym.lean" -o "$ROOT/c2.olean" --setup /dev/stdin <<<"$setup_plain"
check_out_contains "paperlean-timing modules.fast packed="

# Explicit --setup importArts using canonical paths against symlink-bound pack (must still fast-import!).
setup_arts="{\"plugins\":[],\"package\":\"sapp\",\"options\":{},\"name\":\"CheckSym\",\"isModule\":true,\"importArts\":{\"SDep\":[[\"$LP_REAL/SDep.olean\",\"$LP_REAL/SDep.olean.server\",\"$LP_REAL/SDep.olean.private\"],[\"$LP_REAL/SDep.ir.sig\",\"$LP_REAL/SDep.ir\"]]},\"dynlibs\":[]}"
capture env LEAN_PATH="$LP_REAL" LEAN_OLEAN_PACK="$PACK1" LEAN_IMPORT_IMAGE="$IMG1" \
  PAPERLEAN_IMPORT=check PAPERLEAN_IMPORT_TIMING=1 \
  lean "$ROOT/CheckSym.lean" -o "$ROOT/c3.olean" --setup /dev/stdin <<<"$setup_arts"
check_out_contains "paperlean-timing modules.fast packed="

# 2. Workspace 2 sharing the SAME real dependency folder via symlinked `.lake/packages` + same cache.
make_ws "$ROOT/ws2" 31
mkdir -p "$ROOT/ws2/.lake"
ln -s "$ROOT/shared_pkgs_v1" "$ROOT/ws2/.lake/packages"
cd "$ROOT/ws2"
capture lake paperlean prepare --no-native
check_out_contains "1 of their 1 packs are in the cache"
lake paperlean env --json >"$ROOT/ws2_env.json" || fail "ws2 paperlean env failed"
run lake paperlean build

# 3. Symlinked single package (`.lake/packages/sdep` -> real dep dir).
make_ws "$ROOT/ws3" 31
mkdir -p "$ROOT/ws3/.lake/packages"
ln -s "$ROOT/shared_pkgs_v1/sdep" "$ROOT/ws3/.lake/packages/sdep"
cd "$ROOT/ws3"
run lake paperlean prepare --no-native
lake paperlean env --json >"$ROOT/ws3_env.json" || fail "ws3 paperlean env failed"
run lake paperlean build

# 4. Retarget ws1's `.lake/packages` symlink from v1 to v2:
#    `paperlean env` must exit 1 with empty stdout; `status` must show changed; `lean` must see v2.
ln -sfn "$ROOT/shared_pkgs_v2" "$ROOT/ws1/.lake/packages"
cd "$ROOT/ws1"
set +e
lake paperlean env -0 >"$ROOT/retarget.out" 2>"$ROOT/retarget.err"
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "retargeted symlink expected env exit 1, got $rc"
[ ! -s "$ROOT/retarget.out" ] || fail "retargeted symlink wrote to stdout"

capture lake paperlean status
check_out_contains "changed since packing"

cat > "$ROOT/CheckV2.lean" <<'END'
module
public import SDep
public section
theorem okV2 : sdepVal = 99 ∧ sdepV2Only = 123 := ⟨rfl, rfl⟩
end
END
setup_v2='{"plugins":[],"package":"sapp","options":{},"name":"CheckV2","isModule":true,"importArts":{},"dynlibs":[]}'
env LEAN_PATH="$LP_SYM" LEAN_OLEAN_PACK="$PACK1" LEAN_IMPORT_IMAGE="$IMG1" \
  PAPERLEAN_IMPORT=check \
  lean "$ROOT/CheckV2.lean" -o "$ROOT/cv2.olean" --setup /dev/stdin <<<"$setup_v2" \
  || fail "retargeted symlink lean compilation did not see v2"

# 5. Dangling symlink: `paperlean env` reports stale (exit 1, empty stdout), never crashes.
ln -sfn "$ROOT/does_not_exist_target" "$ROOT/ws1/.lake/packages"
set +e
lake paperlean env -0 >"$ROOT/dangle.out" 2>"$ROOT/dangle.err"
rc=$?
set -e
[ "$rc" -eq 1 ] || [ "$rc" -eq 2 ] || fail "dangling symlink expected env exit 1 or 2, got $rc"
[ ! -s "$ROOT/dangle.out" ] || fail "dangling symlink wrote to stdout"

# 6. Plain non-symlinked workspace unchanged.
make_ws "$ROOT/ws_plain" 31
mkdir -p "$ROOT/ws_plain/.lake/packages"
cp -R "$ROOT/shared_pkgs_v1/sdep" "$ROOT/ws_plain/.lake/packages/sdep"
cd "$ROOT/ws_plain"
run lake paperlean prepare --no-native
lake paperlean env --json >"$ROOT/ws_plain_env.json" || fail "plain ws paperlean env failed"
run lake paperlean build
