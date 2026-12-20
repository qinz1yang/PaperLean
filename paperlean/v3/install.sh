#!/usr/bin/env bash
# Overlay a *private copy* of the PaperLean 0.2.8 toolchain.
set -euo pipefail
if [[ $# != 2 && $# != 3 ]]; then
    echo "usage: $0 PRIVATE_RUNTIME STOCK_LEAN_ROOT [--python-only]" >&2
    exit 2
fi
here=$(cd "$(dirname "$0")" && pwd -P)
runtime=$(cd "$1" && pwd -P)
stock=$(cd "$2" && pwd -P)
paper="$runtime/shared/lean"
dest="$paper/lib/paperlean-v3"
[[ -w "$paper/bin" && -x "$stock/bin/lean" && -x "$paper/bin/lean" ]]
[[ $(realpath "$paper") == "$paper" && $(realpath "$paper/bin") == "$paper/bin" ]]
if [[ ${3:-} != --python-only ]]; then
    "$here/build-extractors.sh" "$runtime" "$stock"
    "$here/build-decl-check.sh" "$paper"
    "$here/../../script/build-paperlean-stock-hook.sh" "$paper" "$runtime/.lake-build"
fi
install -d "$dest"/{spec,src/pl_adapter,lean_extractor}
install -m644 "$here"/spec/*.json "$dest/spec/"
install -m644 "$here"/src/pl_adapter/*.py "$dest/src/pl_adapter/"
install -m644 "$here"/lean_extractor/*.lean "$dest/lean_extractor/"
install -m644 "$here/paperlean_v3_builtin.py" "$dest/"
ln -sfn shared/lean/lib/paperlean-v3/paperlean_v3_builtin.py "$runtime/paperlean_v3_builtin.py"
