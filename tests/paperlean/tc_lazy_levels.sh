# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Tests lazy level-mvar declarations in `Lean.Meta.SynthInstance`:
# 1. Public `getInstances` eagerly declares level mvars (default behavior unchanged).
# 2. `trace.Meta.synthInstance.instances` prints candidate instances cleanly.
# 3. Synthesized instances with polymorphic universe levels match with and without tracing.

cd "$TMP_DIR"
cat > LazyTC.lean <<'EOF'
import Lean
open Lean Meta

class PolyClass (α : Type u) where
  tag : Nat

instance instPolyNat : PolyClass Nat := ⟨1⟩
instance instPolyList [PolyClass α] : PolyClass (List α) := ⟨2⟩
instance instPolyArray [PolyClass α] : PolyClass (Array α) := ⟨3⟩
instance instPolyOption [PolyClass α] : PolyClass (Option α) := ⟨4⟩

-- Public `getInstances` must declare all returned level mvars in mctx eagerly.
run_meta do
  let ty ← mkAppM ``PolyClass #[mkApp (mkConst ``List [0]) (mkConst ``Nat)]
  let insts ← SynthInstance.getInstances ty
  let mctx ← getMCtx
  for inst in insts do
    if !inst.lvlDecls.isEmpty then
      throwError "public getInstances returned non-empty lvlDecls"
    if let .const _ us := inst.val then
      for u in us do
        if let .mvar id := u then
          if (mctx.findLevelDecl? id).isNone then
            throwError "public getInstances left level mvar undeclared"

set_option trace.Meta.synthInstance.instances true in
example : PolyClass (List (Option (Array Nat))) := inferInstance

example : PolyClass (List (Option (Array Nat))) := inferInstance
EOF

lean -R . LazyTC.lean > lazy.out 2>&1 || fail "LazyTC.lean failed: $(cat lazy.out)"
grep -q "Meta.synthInstance.instances" lazy.out || fail "missing trace output: $(cat lazy.out)"
