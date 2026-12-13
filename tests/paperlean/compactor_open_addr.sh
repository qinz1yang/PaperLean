# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Tests open-addressing tables in `object_compactor` (`src/runtime/compact.{h,cpp}`): exercises
# table growth, duplicate structural sharing, bignums, strings, and round-trip loading.

cd "$TMP_DIR"
python3 - <<'PY' > BigComp.lean
print("def s0 : String := \"shared_payload_0\"")
for i in range(400):
    print(f"def d{i} : Nat := {10**30 + (i % 17)}")
    print(f"def str{i} : String := \"shared_payload_{i % 13}\"")
    print(f"theorem eq{i} : d{i} = {10**30 + (i % 17)} := rfl")
PY

cat > UseBig.lean <<'EOF'
import BigComp
theorem check_sum : d0 + d17 = d0 + d0 := rfl
theorem check_str : str0 = str13 := rfl
EOF

mkdir -p r1 r2
lean -R . -o r1/BigComp.olean BigComp.lean || fail "BigComp compile 1 failed"
lean -R . -o r2/BigComp.olean BigComp.lean || fail "BigComp compile 2 failed"
cmp -s r1/BigComp.olean r2/BigComp.olean || fail "BigComp.olean not deterministic"

LEAN_PATH="$TMP_DIR/r1:${LEAN_PATH:-}" lean -R . -o r1/UseBig.olean UseBig.lean || fail "UseBig load failed"
