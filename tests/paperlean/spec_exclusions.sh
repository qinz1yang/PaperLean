# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Specializations that Lean's own modules have only as PaperLean builds them (made in the upstream
# modules whose source PaperLean changes, `Lean.PaperLean.SpecExclusions`) must not be reused by code
# PaperLean compiles in other modules: official Lean, reading that code, could neither link nor
# interpret calls to them. The callers of `inline_abi.sh` (`Callers.lean`) reused one on 0.2.3:
# `addMessageContextFull` specialized in `Lean.LibrarySuggestions.SymbolFrequency`, which official
# rc3's library does not define (`rev-compiler` compiler-2).

cd "$TMP_DIR"
# the callers of inline_abi.sh
sed -n "/^cat > \"\$TMP_DIR\/Callers.lean\" <<'EOF2'\$/,/^EOF2\$/p" "$TEST_DIR/paperlean/inline_abi.sh" | sed '1d;$d' > Callers.lean
[ -s Callers.lean ] || fail "could not extract Callers.lean from inline_abi.sh"
run lean -c Callers.c Callers.lean
[ -s Callers.c ] || fail "no C file"
# a specialization of a private declaration of one of the modules PaperLean changes, referenced from
# Callers.c without being defined there
modules='Init_System_IO|Lake_Build_Actions|Lake_Build_Index|Lake_Build_Run|Lean_Compiler_LCNF_EmitC|Lean_Compiler_LCNF_ToLCNF|Lean_Elab_InfoTree_Basic|Lean_Elab_Parallel|Lean_Elab_PreDefinition_Eqns|Lean_Elab_PreDefinition_Structural_Eqns|Lean_LibrarySuggestions_Basic|Lean_LibrarySuggestions_SineQuaNon|Lean_LibrarySuggestions_SymbolFrequency|Lean_Meta_Eqns|Lean_Meta_FunInfo|Lean_Meta_Tactic_LibrarySearch|Lean_Meta_Tactic_Simp_Rewrite|Lean_Meta_WHNF|Lean_Parser_Extension|Std_Async_Select|Std_Sync_Broadcast|Std_Sync_CancellationContext|Std_Sync_Channel'
grep -oE "l_[A-Za-z0-9_]*_at___[A-Za-z0-9_]*__private_($modules)_0__[A-Za-z0-9_]*_spec__[0-9]+" Callers.c | sort -u > reused.txt || true
# Official Lean v4.36.0 defines some of these itself (its own build has them: the specializations of
# `panic` in `Lean.Meta.realizeValue` in `mkEqns`, for one), and calls to those link there. What official Lean could
# not link are the ones that its own library does not define: this checks each against official's shared libraries.
OFFICIAL=${OFFICIAL_LEAN_TOOLCHAIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0}
official_libs=$(ls "$OFFICIAL"/lib/lean/libleanshared*.so 2>/dev/null) ||
  fail "official Lean v4.36.0 not found: $OFFICIAL"
[ -n "$official_libs" ] || fail "official Lean v4.36.0 has no shared libraries: $OFFICIAL"
# (exact names of the symbols official's libraries export: their `.dynsym`, defined, global or weak, default visibility)
python3 -c '
import struct, sys
def exported(path):
    d = open(path, "rb").read()
    assert d[:4] == b"\x7fELF" and d[4] == 2 and d[5] == 1, path
    shoff, = struct.unpack_from("<Q", d, 0x28)
    shentsize, shnum = struct.unpack_from("<HH", d, 0x3A)
    secs = [struct.unpack_from("<IIQQQQIIQQ", d, shoff + i * shentsize) for i in range(shnum)]
    out = set()
    for (_, typ, _, _, off, size, link, _, _, _) in secs:
        if typ != 11:  # SHT_DYNSYM
            continue
        stroff = secs[link][4]
        for j in range(size // 24):
            st_name, st_info, st_other, st_shndx, _, _ = struct.unpack_from("<IBBHQQ", d, off + j * 24)
            if st_shndx == 0 or (st_info >> 4) == 0 or (st_other & 3) != 0:
                continue
            out.add(d[stroff + st_name:d.index(b"\0", stroff + st_name)].decode())
    return out
names = set()
for lib in sys.argv[2:]:
    names |= exported(lib)
assert len(names) > 100000, f"too few exported symbols: {len(names)}"
for sym in open(sys.argv[1]).read().split():
    if sym not in names:
        print(sym)
' reused.txt $official_libs > only_paperlean.txt || fail "could not read the symbols official Lean v4.36.0 exports"
if [ -s only_paperlean.txt ]; then
  cat only_paperlean.txt
  fail "Callers.c calls specializations that only PaperLean's build of Lean's modules has"
fi
true
