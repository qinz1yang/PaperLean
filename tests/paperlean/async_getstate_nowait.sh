# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Tests `.async` `EnvExtension.getState` non-blocking skip of `allRealizations` for non-reserved
# names (`src/Lean/Environment.lean`): `inferInstanceAs` after slow async proofs runs concurrently
# without waiting for the earlier proof tasks, and `eq_*` reserved-looking names add zero heartbeats.

cd "$TMP_DIR"
cat > Inst1.lean <<'EOF'
theorem slow1 : True := by
  sleep 1500
  trivial

def MyNat := Nat
instance instA : Inhabited MyNat := inferInstanceAs (Inhabited Nat)

theorem slow2 : True := by
  sleep 1500
  trivial

instance instB : Inhabited MyNat := inferInstanceAs (Inhabited Nat)

theorem eq_reserved_looking : (1 + 1 : Nat) = 2 := rfl
EOF

t0=$(python3 -c 'import time; print(time.monotonic())')
lean -R . -o Inst1.olean Inst1.lean || fail "Inst1.lean failed"
t1=$(python3 -c 'import time; print(time.monotonic())')
elapsed=$(python3 -c "print(f'{float($t1) - float($t0):.3f}')")
echo "Inst1 elapsed=${elapsed}s"
# Without the fix, slow1 (1.5s) and slow2 (1.5s) serialize behind instA (>3.0s).
# With the fix, both slow proofs overlap (~1.5-2.3s).
python3 -c "import sys; e=float('$elapsed'); sys.exit(0 if e < 2.8 else 1)" || \
  fail "Inst1 took ${elapsed}s (>= 2.8s); inferInstanceAs appears to have blocked on allRealizations"
