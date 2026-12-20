#!/usr/bin/env bash
# Build the V3 Lake CLI for a writable PaperLean release overlay.
# In an ordinary full source build Lake compiles these modules itself.
set -euo pipefail

root=$(cd "${1:?usage: build-paperlean-stock-hook.sh LEAN_ROOT [BUILD_DIR]}" && pwd -P)
src=$(cd "$(dirname "$0")/../src" && pwd -P)
for dir in "$root"/{bin,src/lean/lake/Lake/PaperLean,lib/lean/Lake/PaperLean}; do
  [[ -w "$dir" && "$(realpath "$dir")" == "$dir" ]] || {
    echo "expected a writable private PaperLean installation" >&2
    exit 1
  }
done
if [[ -n ${2:-} ]]; then
  mkdir -p "$2"
  build=$(cd "$2" && pwd -P)
else
  build=$(mktemp -d)
  trap 'rm -rf -- "$build"' EXIT
fi
export LEAN_SYSROOT="$root"
unset LEAN_CC LEAN_PATH
cd "$src/lake"
# Keep all newly generated files separate until a successful link.
out=$(mktemp -d "$build/hook.XXXXXXXX")
mkdir -p "$out/Lake/PaperLean" "$out/Lake/CLI"
for dep in "$root"/lib/lean/Lake/*; do
  [[ -e "$out/Lake/${dep##*/}" ]] || ln -s "$dep" "$out/Lake/"
done
for dep in "$root"/lib/lean/Lake/{PaperLean,CLI}/*; do
  case "$dep" in
    */PaperLean/Heartbeats.*|*/PaperLean/StockAdaptV3.*|*/PaperLean/Cli.*|*/CLI/Main.*) continue ;;
  esac
  ln -s "$dep" "$out/${dep#"$root/lib/lean/"}"
done
export LEAN_PATH="$out"
objs=() jobs=()
for m in Lake/PaperLean/{Heartbeats,StockAdaptV3,Cli} Lake/CLI/Main LakeMain; do
  "$root/bin/lean" -j4 -Dcompiler.postponeCompile=false "$m.lean" \
    -o "$out/$m.olean" -i "$out/$m.ilean" -c "$out/$m.c"
  "$root/bin/leanc" -O2 -c "$out/$m.c" -o "$out/$m.o" &
  jobs+=("$!")
  objs+=("$out/$m.o")
done
for job in "${jobs[@]}"; do wait "$job"; done
"$root/bin/leanc" -leanshared -rdynamic "${objs[@]}" -lLake_shared \
  -lleanshared -lleanshared_2 -lleanshared_1 -lInit_shared \
  -Wl,-rpath,'$ORIGIN/../lib/lean:$ORIGIN/../lib' -o "$out/pl-stock-hook"
LD_LIBRARY_PATH="$root/lib/lean:$root/lib" LAKE_HOME="$root" \
  "$out/pl-stock-hook" paperlean --help | grep -q -- '--stock-adapt-v3'

install_hook_file() {
  local dest="$3/${2##*/}"
  install -m "$1" "$2" "$dest.new.$$"
  mv -f "$dest.new.$$" "$dest"
}
for m in Lake/PaperLean/{Heartbeats,StockAdaptV3,Cli}; do
  install_hook_file 644 "$m.lean" "$root/src/lean/lake/Lake/PaperLean"
  for artifact in "$out/$m".{olean*,ilean,ir*}; do
    install_hook_file 644 "$artifact" "$root/lib/lean/Lake/PaperLean"
  done
done
install_hook_file 755 "$out/pl-stock-hook" "$root/bin"
install_hook_file 755 "$src/bin/paperlean" "$root/bin"
