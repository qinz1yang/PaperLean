# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Tests deferred builtin simproc registration (`Lean.Meta.Simp`): builtin simproc key/proc tables
# are flushed in exact registration order and match official Lean's table when available.

cd "$TMP_DIR"
cat > SimprocCheck.lean <<'EOF'
import Lean
open Lean Meta Simp

def main : IO Unit := do
  let tbl ← builtinSimprocDeclsRef.get
  let ks := tbl.keys.toList.map (·.1)
  let ps := tbl.procs.toList.map (·.1)
  if ks.length < 100 || ks.length != ps.length then
    throw <| IO.userError s!"unexpected builtin simproc table sizes: keys={ks.length} procs={ps.length}"
  let h := ks.foldl (fun acc n => mixHash acc (hash n)) 17
  IO.println s!"SIMPROC_TABLE keys={ks.length} procs={ps.length} hash={h}"
  -- Verify a well-known builtin simproc reduces arithmetic via simp
EOF

cat > SimpTest.lean <<'EOF'
theorem t1 : (123 + 456 : Nat) = 579 := by simp
theorem t2 : (10 * 20 - 5 : Nat) = 195 := by simp
EOF

lean --run SimprocCheck.lean > cand.out || fail "SimprocCheck failed"
grep -q "^SIMPROC_TABLE " cand.out || fail "unexpected output: $(cat cand.out)"
lean -R . SimpTest.lean || fail "SimpTest failed"

OFFICIAL=${OFFICIAL_LEAN_TOOLCHAIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0}
if [ -x "$OFFICIAL/bin/lean" ]; then
  env -u LD_LIBRARY_PATH -u LEAN_SYSROOT -u LEAN_PATH \
    PATH="$OFFICIAL/bin:/usr/bin:/bin" LEAN_SYSROOT="$OFFICIAL" \
    LD_LIBRARY_PATH="$OFFICIAL/lib/lean:$OFFICIAL/lib" \
    "$OFFICIAL/bin/lean" --run SimprocCheck.lean > off.out || fail "official SimprocCheck failed"
  cmp -s cand.out off.out || fail "builtinSimprocDeclsRef differs from official: cand=$(cat cand.out) off=$(cat off.out)"
fi
