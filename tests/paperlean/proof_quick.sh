# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Tests `Meta.isProofQuick` (`Lean.Meta.InferType`), which decides on the type of a constant with
# its universe parameters where that decides it for every instantiation: its answers for every
# constant of `Init`, with parameters, zeros and ones as levels and applied to several numbers of
# arguments, are official Lean's (the expected digest is official Lean 4.36.0's, which the same file gives with
# the official toolchain; official rc3's was `65972 constants, ... digest 8027908856257154066`). And that an
# instance of a class in `Type (max u v)`, a level that is never zero, is decided so (without the entry
# of the cache of `instantiateTypeLevelParams` for it that Lean's path adds).

# Run the fixed official oracle over exactly its constants. The candidate can add definitions to Init;
# missing or changed official answers must still fail the original count and digest.
OFFICIAL=${OFFICIAL_LEAN_TOOLCHAIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0}
[ -x "$OFFICIAL/bin/lean" ] || fail "official Lean v4.36.0 not found: $OFFICIAL"
cd "$TMP_DIR"
cat > InitNames.lean <<'EOF2'
import Lean
open Lean
run_meta do
  let env ← getEnv
  for (n, _) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      if env.header.moduleNames[idx]!.getRoot == `Init then
        IO.println (toJson n).compress
EOF2
"$OFFICIAL/bin/lean" InitNames.lean > init-rc3.names || fail "could not enumerate official Init"
cat > "$TMP_DIR/ProofQuick.lean" <<'EOF2'
import Lean
open Lean Meta

/-! `isProofQuick` of every constant of `Init`, with universe parameters, zeros and ones as levels,
applied to 0 to 3 arguments and to as many as its type has binders: counts of the answers and a
digest of them, to compare with official Lean's. -/

run_meta do
  let env ← getEnv
  let official : Std.HashSet String := (← IO.FS.lines "init-rc3.names").foldl (·.insert ·) {}
  let mut names : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      if env.header.moduleNames[idx]!.getRoot == `Init && official.contains (toJson n).compress then
        names := names.push n
  names := names.qsort Name.quickLt
  let mut digest : UInt64 := 7
  let mut counts : Array Nat := #[0, 0, 0]
  for n in names do
    let some ci := env.find? n | continue
    let ps := ci.levelParams
    let binders := ci.type.getForallBinderNames.length
    for us in [ps.map mkLevelParam, ps.map fun _ => .zero, ps.map fun _ => .succ .zero] do
      for arity in [0, 1, 2, 3, binders] do
        let e := mkAppN (.const n us) (.replicate arity (mkConst ``Nat.zero))
        let r ← isProofQuick e
        let i := match r with | .false => 0 | .true => 1 | .undef => 2
        counts := counts.modify i (· + 1)
        digest := mixHash digest (mixHash (hash n) (hash (arity * 3 + i)))
  logInfo m!"{names.size} constants, false/true/undef {counts}, digest {digest}"
EOF2
cd "$TMP_DIR"
lean ProofQuick.lean > proof_quick.out 2>&1 || fail "ProofQuick.lean failed: $(cat proof_quick.out)"
echo "66150 constants, false/true/undef [146716, 634395, 211139], digest 13300241065238612776" |
  $DIFF -- - proof_quick.out || fail "isProofQuick answers otherwise than Lean"
cat > NeverZero.lean <<'EOF2'
import Lean
open Lean Meta

/-! `isProofQuick` of an instance of a class in `Type (max u v)`, and whether it instantiated the
instance's universe parameters. -/

universe u v
class Two (α : Type u) (β : Type v) : Type (max u v) where
instance instTwo {α : Type u} {β : Type v} : Two α β := ⟨⟩

run_meta do
  modifyThe Core.State fun s => { s with cache := {} }
  let r ← isProofQuick (mkApp2 (.const ``instTwo [.zero, .zero]) (mkConst ``Nat) (mkConst ``Nat))
  let r := match r with | .false => "false" | .true => "true" | .undef => "undef"
  logInfo m!"{r}, instantiated: {(← getThe Core.State).cache.instLevelType.contains ``instTwo}"
EOF2
lean NeverZero.lean > never_zero.out 2>&1 || fail "NeverZero.lean failed: $(cat never_zero.out)"
grep -q "false, instantiated: false$" never_zero.out ||
  fail "a level that is never zero was not decided without instantiating: $(cat never_zero.out)"
