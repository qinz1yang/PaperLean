#!/usr/bin/env bash
# Build once in a private runtime. No source compilation at worker startup.
# Usage: build-extractors.sh RUNTIME STOCK_LEAN_ROOT
set -euo pipefail
if [[ $# != 2 ]]; then
    echo "Usage: $0 RUNTIME STOCK_LEAN_ROOT" >&2
    exit 2
fi
runtime=$(cd "$1" && pwd -P)
paper="$runtime/shared/lean"
stock=$(cd "$2" && pwd -P)
src=$(cd "$(dirname "$0")/lean_extractor" && pwd -P)
mkdir -p "$runtime/.extractor-build"
work=$(mktemp -d "$runtime/.extractor-build/build.XXXXXXXX")
cleanup() {
    if [[ $? != 0 ]]; then
        echo "Build retained at $work" >&2
        return
    fi
    # Allow just-closed linker files to disappear on network filesystems.
    local delay
    for delay in 0 1 2 4; do
        sleep "$delay"
        if rm -rf -- "$work" 2>/dev/null; then return; fi
    done
    echo "Installed tools successfully. Build scratch still in use at $work" >&2
}
trap cleanup EXIT
unset LEAN_CC LEAN_SRC_PATH LD_PRELOAD PL_BATCH_PATH
export TMPDIR="$work"

select_compiler() {
    export LEAN_SYSROOT="$1" LD_LIBRARY_PATH="$1/lib/lean" LEAN_PATH="$2"
    mkdir -p "$LEAN_PATH"
    cd "$LEAN_PATH"
    [[ $("$1/bin/lean" --githash) == 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9 ]]
}

compile_module() {
    "$LEAN_SYSROOT/bin/lean" -j2 -R "$src" -o "$1.olean" -c "$1.c" "$src/$1.lean"
    "$LEAN_SYSROOT/bin/leanc" -O2 -DNDEBUG -c "$1.c" -o "$1.o"
}

link_tool() {
    local target="$1"
    shift
    "$LEAN_SYSROOT/bin/leanc" -o "$target" "$@"
    LD_LIBRARY_PATH="$LEAN_SYSROOT/lib/lean" "./$target" --help
}

build_metadata() (
    select_compiler "$stock" "$work/stock"
    compile_module BatchFrontendWorker
    compile_module StockMetadataMain
    # Link the Stock libraries statically so a PaperLean search path cannot
    # change the implementation of header parsing or object inspection.
    link_tool pl-stock-metadata BatchFrontendWorker.o StockMetadataMain.o
)

build_paper() (
    select_compiler "$paper" "$work/paper"
    compile_module BatchFrontendWorker
    compile_module ImportClosure & closure=$!
    compile_module AnalyzeNanoda & analyzer=$!
    compile_module ExtractInfo & extract=$!
    compile_module ExportProofDAG & dag=$!
    wait "$closure"
    wait "$analyzer"
    wait "$extract"
    wait "$dag"
    compile_module BatchMain & batch_main=$!
    compile_module ExtractInfoMain & extract_main=$!
    compile_module ExportProofDAGMain & dag_main=$!
    wait "$batch_main"
    wait "$extract_main"
    wait "$dag_main"
    # The release leanc does not add shared libraries when linking executables.
    flags=(-leanshared -lleanshared -lleanshared_2 -lleanshared_1 -lInit_shared '-Wl,-rpath,$ORIGIN/../lib/lean')
    link_tool pl-import-closure ImportClosure.o "${flags[@]}"
    link_tool pl-analyze-nanoda AnalyzeNanoda.o -lLeanExport "${flags[@]}"
    link_tool pl-extract-info BatchFrontendWorker.o ExtractInfo.o ExtractInfoMain.o "${flags[@]}"
    link_tool pl-export-proof-dag BatchFrontendWorker.o ExportProofDAG.o ExportProofDAGMain.o "${flags[@]}"
    link_tool pl-batch-worker BatchFrontendWorker.o ExtractInfo.o ExportProofDAG.o BatchMain.o "${flags[@]}"
)

build_metadata & metadata=$!
build_paper & frontends=$!
status=0
wait "$metadata" || status=1
wait "$frontends" || status=1
if [[ $status != 0 ]]; then exit "$status"; fi

install -d "$paper/lib/paperlean-v3/extractors"
mv -f "$work/stock/pl-stock-metadata" "$paper/lib/paperlean-v3/extractors/"
mv -f "$work"/paper/pl-* "$paper/bin/"
