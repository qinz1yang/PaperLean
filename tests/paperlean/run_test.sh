# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
NAME="$1"
FILE="$(realpath "$1")"
# The tests start without the variables that change what PaperLean does, whatever the caller set.
# (`${!PAPERLEAN_@}`, not `compgen -e`: bash built without programmable completion, as Nix's, has no `compgen`)
unset ${!PAPERLEAN_@} LEAN_OLEAN_PACK LEAN_IMPORT_IMAGE ELAN_TOOLCHAIN
# Apple's Python launcher exports its own SDK and search paths to child shells.
# Test the default native driver; individual tests provide explicit overrides when required.
unset CPATH LIBRARY_PATH SDKROOT
# Each test has a cache of prepared data of its own, not the user's.
export PAPERLEAN_CACHE_DIR="$(cd "$TMP_DIR" && pwd -P)/paperlean-cache"
# A test's LD_PRELOAD fault-injection library: `preload_cc <out.so> <source.c> [<flag>...]` builds it with the first C
# compiler that can, among $CC, cc, gcc and clang. (Test environments put the toolchain's bin/ first on PATH, and its
# bundled clang has no system headers: `${CC:-cc}` with CC=clang resolved to it, and every such check was skipped as
# "no C compiler".) A test that cannot build its library FAILS: a check that cannot run must not pass as skipped.
preload_cc() {
  local out=$1 src=$2 c p; shift 2; local tried=()
  for c in ${CC:-} cc gcc clang; do
    p=$(command -v "$c" 2>/dev/null) || continue
    if "$p" -shared -fPIC -O1 -o "$out" "$src" "$@" -ldl > "$out.cc.log" 2>&1; then
      echo "LD_PRELOAD library $(basename "$out") built with $p"
      return 0
    fi
    tried+=("$p: $(grep -m1 -i 'error' "$out.cc.log" || head -1 "$out.cc.log")")
  done
  fail "no C compiler could build the LD_PRELOAD library $src (tried: ${tried[*]:-no compiler found})"
}
source "$1"
