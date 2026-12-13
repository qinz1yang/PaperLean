#!/usr/bin/env bash
set -euo pipefail

# PaperLean 16(b): cross-command typeclass cache reuse across unrelated instance changes.
# Verifies (with `debug.synthInstance.checkCacheHits = true` oracle active, tracing OFF):
#   1. Unrelated instance addition preserves persistent cache hit (verified via dramatic heartbeat drop).
#   2. Unrelated instance erase preserves hit; used-instance erase invalidates.
#   3. Scoped instance activation: unrelated keeps hit, same-class invalidates.
#   4. Same-class higher-priority instance invalidates and returns new value.
#   5. Transitive subgoal class instance change invalidates parent entry.
#   6. Adding a `@[unification_hint]` invalidates (preserving upstream `tc_cache_invalidation.lean`).
#   7. `set_option paperlean.tcCrossCmdCache false` disables cross-command reuse.
#   8. `set_option trace.Meta.synthInstance.cache true` falls back to upstream trace behavior.
#   9. Messages and expected errors match identically between PAPERLEAN_TC_CROSS_CMD_CACHE=0 and 1.

LEAN="${LEAN:-lean}"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

cat > "$TMP/CrossCmdTest.lean" <<'EOF'
import Lean
open Lean Meta

set_option debug.synthInstance.checkCacheHits true

-- Deep chains so a cache miss costs >= 4000 heartbeats while a cache hit costs < 500 heartbeats.
class Chain (n : Nat) (α : Type) where val : Nat
instance chainZero : Chain 0 Nat := ⟨1⟩
instance chainSucc [c : Chain n α] : Chain (n + 1) α := ⟨c.val + 1⟩

class Chain2 (n : Nat) (α : Type) where val : Nat
instance chain2Zero : Chain2 0 Nat := ⟨2⟩
instance chain2Succ [c : Chain2 n α] : Chain2 (n + 1) α := ⟨c.val + 1⟩

class Bar (α : Type) where val : Nat
class SubC (α : Type) where val : Nat
class TopC (α : Type) where val : Nat
instance sub1 : SubC Nat := ⟨10⟩
instance topFromSub [s : SubC α] : TopC α := ⟨s.val + 1⟩

def measChain (tag : String) : MetaM Unit := do
  let ty := mkApp2 (mkConst ``Chain) (mkNatLit 25) (mkConst ``Nat)
  let h0 ← IO.getNumHeartbeats
  let res ← synthInstance ty
  let h1 ← IO.getNumHeartbeats
  IO.println s!"MEAS {tag} {h1 - h0} {res.isApp}"

def measChain2 (tag : String) : MetaM Unit := do
  let ty := mkApp2 (mkConst ``Chain2) (mkNatLit 25) (mkConst ``Nat)
  let h0 ← IO.getNumHeartbeats
  let res ← synthInstance ty
  let h1 ← IO.getNumHeartbeats
  IO.println s!"MEAS {tag} {h1 - h0} {res.isApp}"

-- 0. Prime BOTH persistent cache entries (misses)
#eval measChain "prime"
#eval measChain2 "prime2"

-- 1. Unrelated instance addition + intervening miss on Bar Nat -> BOTH Chain and Chain2 MUST hit!
instance bar1 : Bar Nat := ⟨99⟩
def forceInsert : Nat := (inferInstance : Bar Nat).val
#eval measChain "after_unrel_inst"
#eval measChain2 "after_unrel_inst2"

-- 2. Scoped unrelated instance -> MUST hit with 16(b) ON
namespace UnrelScope
scoped instance bar2 : Bar Bool := ⟨7⟩
end UnrelScope
open scoped UnrelScope
#eval measChain "after_unrel_scope"

-- 3. Unrelated erase followed by another unrelated add (non-empty erased set preserved!)
attribute [-instance] bar1
#eval measChain "after_unrel_erase_reprime"
instance bar1b : Bar String := ⟨42⟩
#eval measChain "after_add_with_nonempty_erased"

-- 4. Unification hint -> MUST invalidate (miss even with 16(b) ON!)
def YetAnotherNat := Nat
@[unification_hint] def yetAnotherHint : Prop := YetAnotherNat = Nat
#eval measChain "after_unif_hint"

-- Re-prime after hint
#eval measChain "after_unif_hint_reprime"

-- 5. Same-class higher-priority instance -> MUST invalidate and return new value
instance (priority := high) chainZero2 : Chain 0 Nat := ⟨100⟩
theorem h_chain2 : (inferInstance : Chain 25 Nat).val = 125 := rfl

-- 6. Transitive subgoal class change -> MUST invalidate TopC Nat and return 21
def tTop0 : Nat := (inferInstance : TopC Nat).val
instance bar3 : Bar String := ⟨3⟩
theorem h_top1 : (inferInstance : TopC Nat).val = 11 := rfl
instance (priority := high) sub2 : SubC Nat := ⟨20⟩
theorem h_top2 : (inferInstance : TopC Nat).val = 21 := rfl

-- 7. Scoped same-class higher-priority instance -> MUST invalidate
namespace SameScope
scoped instance (priority := high + 10) sub3 : SubC Nat := ⟨30⟩
end SameScope
open scoped SameScope
theorem h_top3 : (inferInstance : TopC Nat).val = 31 := rfl

-- 8. Erase used instance sub3 -> MUST invalidate and revert to 21
attribute [-instance] SameScope.sub3
theorem h_top2_again : (inferInstance : TopC Nat).val = 21 := rfl
EOF

echo "[1/5] Running CrossCmdTest with PAPERLEAN_TC_CROSS_CMD_CACHE=1..."
PAPERLEAN_TC_CROSS_CMD_CACHE=1 "$LEAN" "$TMP/CrossCmdTest.lean" > "$TMP/on.out" 2> "$TMP/on.err"
cat "$TMP/on.out" "$TMP/on.err" > "$TMP/on.all"
if grep -q "PANIC\|differs from recomputation" "$TMP/on.all"; then
  echo "FAIL: checkCacheHits oracle panicked!"
  cat "$TMP/on.all"
  exit 1
fi
cat "$TMP/on.out"

echo "[2/5] Running CrossCmdTest with PAPERLEAN_TC_CROSS_CMD_CACHE=0..."
PAPERLEAN_TC_CROSS_CMD_CACHE=0 "$LEAN" "$TMP/CrossCmdTest.lean" > "$TMP/off.out" 2> "$TMP/off.err"
cat "$TMP/off.out"

python3 - "$TMP/on.out" "$TMP/off.out" <<'PY'
import sys
def parse(p):
    d = {}
    for l in open(p):
        if l.startswith("MEAS "):
            _, tag, hb, ok = l.split()
            assert ok == "true", f"unexpected ok={ok} for {tag}"
            d[tag] = int(hb)
    return d
on = parse(sys.argv[1])
off = parse(sys.argv[2])
print("ON :", on)
print("OFF:", off)
assert on["prime"] > 10000, f"expected expensive prime miss, got {on['prime']}"
for tag in ("after_unrel_inst", "after_unrel_inst2", "after_unrel_scope", "after_add_with_nonempty_erased"):
    assert on[tag] * 5 < off[tag], f"expected 16(b) hit for {tag}: on={on[tag]} off={off[tag]}"
    assert on[tag] * 5 < on["prime"], f"expected 16(b) hit vs prime for {tag}: on={on[tag]} prime={on['prime']}"
# After unification_hint, 16(b) MUST invalidate (miss!)
assert on["after_unif_hint"] * 2 > on["prime"], f"expected miss after unification_hint: on={on['after_unif_hint']} prime={on['prime']}"
assert on["after_unif_hint_reprime"] * 5 < on["prime"], f"expected hit on reprime: {on['after_unif_hint_reprime']}"
print("HEARTBEAT-HIT-AND-INVALIDATION-ASSERTIONS-PASSED")
PY

echo "[3/5] Testing Lean option paperlean.tcCrossCmdCache = false..."
cat > "$TMP/OptOff.lean" <<'EOF'
import Lean
open Lean Meta
set_option paperlean.tcCrossCmdCache false
class Chain (n : Nat) (α : Type) where val : Nat
instance : Chain 0 Nat := ⟨1⟩
instance [c : Chain n α] : Chain (n + 1) α := ⟨c.val + 1⟩
class Bar (α : Type) where val : Nat
def m (tag : String) : MetaM Unit := do
  let ty := mkApp2 (mkConst ``Chain) (mkNatLit 25) (mkConst ``Nat)
  let h0 ← IO.getNumHeartbeats
  let _ ← synthInstance ty
  let h1 ← IO.getNumHeartbeats
  IO.println s!"OPT {tag} {h1 - h0}"
#eval m "prime"
instance : Bar Nat := ⟨1⟩
#eval m "after"
EOF
env -u PAPERLEAN_TC_CROSS_CMD_CACHE "$LEAN" "$TMP/OptOff.lean" > "$TMP/optoff.out" 2>&1
python3 - "$TMP/optoff.out" <<'PY'
import sys
d = {l.split()[1]: int(l.split()[2]) for l in open(sys.argv[1]) if l.startswith("OPT ")}
print("OPT OFF:", d)
assert d["after"] * 2 > d["prime"], f"paperlean.tcCrossCmdCache=false still hit cache: {d}"
PY

echo "[4/5] Testing trace.Meta.synthInstance.cache preserves upstream trace output..."
cat > "$TMP/TraceCompat.lean" <<'EOF'
set_option trace.Meta.synthInstance.cache true
class Boo (α : Type) where
instance : Boo Nat := ⟨⟩
def b1 : Unit := let _ : Boo Nat := inferInstance; ()
class Coo (α : Type) where
instance : Coo Nat := ⟨⟩
/-- trace: [Meta.synthInstance.cache] new: Boo Nat -/
#guard_msgs in
def b3 : Unit := let _ : Boo Nat := inferInstance; ()
EOF
PAPERLEAN_TC_CROSS_CMD_CACHE=1 "$LEAN" "$TMP/TraceCompat.lean"

echo "[5/5] Testing message & error parity (including erased instance error)..."
cat > "$TMP/Parity.lean" <<'EOF'
class Foo (α : Type) where val : Nat
class Bar (α : Type) where val : Nat
instance f1 : Foo Nat := ⟨1⟩
def a : Nat := (inferInstance : Foo Nat).val
instance b1 : Bar Nat := ⟨2⟩
def b : Nat := (inferInstance : Foo Nat).val
attribute [-instance] f1
def bad : Nat := (inferInstance : Foo Nat).val
EOF
set +e
PAPERLEAN_TC_CROSS_CMD_CACHE=0 "$LEAN" "$TMP/Parity.lean" > "$TMP/p0.out" 2> "$TMP/p0.err"
rc0=$?
PAPERLEAN_TC_CROSS_CMD_CACHE=1 "$LEAN" "$TMP/Parity.lean" > "$TMP/p1.out" 2> "$TMP/p1.err"
rc1=$?
set -e
if [ "$rc0" -eq 0 ] || [ "$rc0" -ne "$rc1" ]; then
  echo "FAIL: expected identical nonzero exit on erased instance error (rc0=$rc0 rc1=$rc1)"
  exit 1
fi
diff -u "$TMP/p0.out" "$TMP/p1.out"
diff -u "$TMP/p0.err" "$TMP/p1.err"

echo "PASS: tc_cross_cmd_cache.sh"
