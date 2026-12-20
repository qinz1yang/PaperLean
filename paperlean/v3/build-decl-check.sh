#!/usr/bin/env bash
# Build the object-level admission check alongside the PaperLean compiler.
set -euo pipefail
if [[ $# != 1 ]]; then
  echo "usage: $0 PAPERLEAN_ROOT" >&2
  exit 2
fi
root=$(cd "$1" && pwd -P)
export LEAN_SYSROOT="$root" LEAN_PATH= LD_LIBRARY_PATH="$root/lib/lean"
work=$(mktemp -d "$PWD/.decl-check.XXXXXXXX")
# Files recently closed by the linker can still be busy on network filesystems.
cleanup() {
  if ! rm -rf "$work" 2>/dev/null; then
    sleep 1
    rm -rf "$work"
  fi
}
trap cleanup EXIT
export TMPDIR="$work"
cd "$(dirname "$0")"
"$root/bin/lean" -c "$work/check.c" VerifyDeclarations.lean
"$root/bin/leanc" -O2 -DNDEBUG -o "$work/pl-verify-decls" "$work/check.c" \
  -leanshared -lleanshared '-Wl,-rpath,$ORIGIN/../lib/lean'
mv "$work/pl-verify-decls" "$root/bin/pl-verify-decls"
