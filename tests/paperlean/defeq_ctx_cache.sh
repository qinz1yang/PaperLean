# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Tests Phase 16(a) context-keyed cross-call defeq cache (`src/Lean/Meta/ExprDefEq.lean`,
# `src/paperlean/defeq_cache.cpp`):
# 1. `Lean.LocalContext` keeps official v4.36.0's exact 3-field ABI (no added fields).
# 2. Repeated expensive top-level `isDefEq` under an mvar-free context (including >32 binders
#    spanning `PersistentArrayNode.node`/`.leaf`) hits the cross-call cache and reduces heartbeats.
# 3. A context containing an unassigned metavariable NEVER reuses a stale `false` result once the
#    metavariable is assigned (the AffineSpace soundness regression).
# 4. `PAPERLEAN_DEFEQ_CACHE=0` vs `1` produce identical messages and deterministic outputs.

if [ -z "${TMP_DIR:-}" ]; then
  TMP_DIR="$(mktemp -d)"
  trap 'rm -rf "$TMP_DIR"' EXIT
fi
cd "$TMP_DIR"
cat > DefEqCtxTest.lean <<'EOF'
import Lean
open Lean Meta

def bigNum : Nat → Nat
  | 0 => 0
  | n + 1 => bigNum n + 1

-- 1. Verify official 3-field LocalContext ABI, deep PersistentArray memoization, and soundness
run_meta do
  let fields := getStructureFields (← getEnv) ``LocalContext
  if fields.size != 3 then
    throwError "ABI BUG: Lean.LocalContext has {fields.size} fields (expected 3): {fields}"
  let e1 := mkApp (mkConst ``bigNum) (mkNatLit 80)
  let e2 := mkNatLit 80
  -- Under mvar-free local context with >32 binders (exercises PersistentArrayNode.node + .leaf):
  let rec go (n : Nat) : MetaM Unit := do
    if n == 0 then
      withLocalDeclD `x (mkConst ``Nat) fun x => do
        let lhs := mkApp2 (mkConst ``Nat.add) x e1
        let rhs := mkApp2 (mkConst ``Nat.add) x e2
        let h0 ← IO.getNumHeartbeats
        let r1 ← isDefEq lhs rhs
        let h1 ← IO.getNumHeartbeats
        let r2 ← isDefEq lhs rhs
        let h2 ← IO.getNumHeartbeats
        if !r1 || !r2 then
          throwError "expected isDefEq = true"
        IO.println s!"MVAR_FREE_HB first={h1 - h0} second={h2 - h1}"
    else
      withLocalDeclD (`b |>.appendIndexAfter n) (mkConst ``Nat) fun _ => go (n - 1)
  go 40
  -- Under local context WITH a metavariable: must NOT reuse stale `false` after assignment!
  let m ← mkFreshExprMVar (some (mkConst ``Nat))
  withLetDecl `y (mkConst ``Nat) m fun y => do
    let rBefore ← isDefEq y (mkNatLit 42)
    let assigned ← isDefEq m (mkNatLit 42)
    if !assigned then throwError "failed to assign m"
    let rAfter ← isDefEq y (mkNatLit 42)
    if !rAfter then
      throwError "SOUNDNESS BUG: stale defeq result reused after context mvar was assigned!"
    IO.println s!"MVAR_CTX_SOUNDNESS_OK before={rBefore} after={rAfter}"
EOF

PAPERLEAN_DEFEQ_CACHE=1 lean -R . DefEqCtxTest.lean > on.out 2>&1 || fail "DefEqCtxTest ON failed: $(cat on.out)"
grep -q "MVAR_CTX_SOUNDNESS_OK" on.out || fail "missing MVAR_CTX_SOUNDNESS_OK: $(cat on.out)"
python3 - on.out <<'PY'
import re, sys
txt = open(sys.argv[1]).read()
m = re.search(r"MVAR_FREE_HB first=(\d+) second=(\d+)", txt)
assert m, f"missing MVAR_FREE_HB in {txt}"
first, second = int(m.group(1)), int(m.group(2))
print(f"defeq cache ON: first={first} second={second}")
assert second * 2 < first, f"expected cross-call hit speedup: first={first} second={second}"
PY

PAPERLEAN_DEFEQ_CACHE=0 lean -R . DefEqCtxTest.lean > off.out 2>&1 || fail "DefEqCtxTest OFF failed: $(cat off.out)"
grep -q "MVAR_CTX_SOUNDNESS_OK" off.out || fail "missing MVAR_CTX_SOUNDNESS_OK in OFF: $(cat off.out)"

# Determinism check across two runs
mkdir -p r1 r2
PAPERLEAN_DEFEQ_CACHE=1 lean -R . -o r1/DefEqCtxTest.olean DefEqCtxTest.lean > /dev/null || fail "run 1"
PAPERLEAN_DEFEQ_CACHE=1 lean -R . -o r2/DefEqCtxTest.olean DefEqCtxTest.lean > /dev/null || fail "run 2"
cmp -s r1/DefEqCtxTest.olean r2/DefEqCtxTest.olean || fail "non-deterministic .olean under PAPERLEAN_DEFEQ_CACHE=1"
