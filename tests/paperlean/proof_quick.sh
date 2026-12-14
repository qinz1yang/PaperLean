# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Tests `Meta.isProofQuick` (`Lean.Meta.InferType`): its answers for every constant of `Init`, with
# parameters, zeros and ones as levels and applied to several numbers of arguments, are official
# Lean's (the expected digest is official Lean 4.36.0's), and `isProofQuick` warms `instLevelType`
# consistently with official Lean so subsequent `synthInstance` queries never suffer a cold-cache
# heartbeat regression.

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
grep -q "false, instantiated: true$" never_zero.out ||
  fail "isProofQuick did not warm instLevelType consistently with official Lean: $(cat never_zero.out)"

# H4 fresh-budget regression: `isProofQuick` followed by `inferType` inside a fresh 1,000-raw-hb
# budget on a balanced depth-9 (and depth-8) polymorphic PProd/ULift type tree must NOT shift
# instantiation cost into the inner budget or time out where official Lean v4.36.0 passes.
python3 - <<'PY' > H4Depth9.lean
def node(d, k):
    if d == 0:
        return f"(ULift.{{u}} (Fin {k}))"
    return f"(PProd {node(d - 1, 2 * k)} {node(d - 1, 2 * k + 1)})"

print(f"""import Lean
open Lean Meta
universe u
def payload (_ : {node(9, 1)}) : Nat := 0
set_option Elab.async false
run_meta do
  let expr := mkConst ``payload [.zero]
  let start ← IO.getNumHeartbeats
  discard <| isProofQuick expr
  let after ← IO.getNumHeartbeats
  IO.println s!"PRE={{after-start}}"
  Core.withCurrHeartbeats do
    withTheReader Core.Context (fun ctx => {{ ctx with maxHeartbeats := 1000 }}) do
      let before ← IO.getNumHeartbeats
      let typ ← inferType expr
      let cost := (← IO.getNumHeartbeats) - before
      IO.println s!"INFER={{cost}}"
      unless ← isDefEq typ typ do throwError "unexpected type"
""")
PY
env -u LEAN_PATH -u LEAN_SYSROOT -u LD_LIBRARY_PATH -u DYLD_LIBRARY_PATH \
    -u PAPERLEAN_DATA -u LEAN_OLEAN_PACK -u LEAN_IMPORT_IMAGE -u PAPERLEAN_NATIVE_LIBS \
    "$OFFICIAL/bin/lean" -j1 H4Depth9.lean > h4_off.out 2>&1 || fail "official H4Depth9.lean failed: $(cat h4_off.out)"
lean -j1 H4Depth9.lean > h4_cand.out 2>&1 || fail "H4 regression: candidate timed out on fresh 1000-hb budget after isProofQuick: $(cat h4_cand.out)"
python3 - h4_off.out h4_cand.out <<'PY'
import re, sys
off = open(sys.argv[1]).read()
cand = open(sys.argv[2]).read()
m_o = re.search(r"INFER=(\d+)", off)
m_c = re.search(r"INFER=(\d+)", cand)
assert m_o and m_c, f"missing INFER: off={off!r} cand={cand!r}"
io, ic = int(m_o.group(1)), int(m_c.group(1))
print(f"H4 depth-9 fresh-budget INFER: official={io} candidate={ic}")
assert ic <= io, f"H4 regression: candidate INFER={ic} > official={io}"
PY
