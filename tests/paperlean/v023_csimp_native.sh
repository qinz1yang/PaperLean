cp "$TEST_DIR/paperlean/v023_csimp_native.lean" "$TMP_DIR/Choices.lean"
cd "$TMP_DIR"
run lean -c Choices.c Choices.lean
run leanc -O1 -o Choices Choices.c
run bash -c './Choices > choices.out'
# The same program built by official Lean v4.36.0 must choose the same implementations.
official="${OFFICIAL_LEAN_TOOLCHAIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0}"
[ -x "$official/bin/lean" ] || fail "official Lean not found: $official"
run env -u LEAN_SYSROOT "$official/bin/lean" -c Official.c Choices.lean
run env -u LEAN_SYSROOT "$official/bin/leanc" -O1 -o Official Official.c
run bash -c './Official > official.out'
cmp -s official.out choices.out || { diff official.out choices.out; fail "CSimp implementations differ from official's"; }
