# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Regression for Bug 4 (un-memoized `rawField.instantiateLevelParams` in `WHNF.unfoldDefaultProj?`):
# 1. Constructs a universe-polymorphic typeclass instance `polyInst.{u}` whose field `.payload`
#    is projected repeatedly at a non-identity universe level (`u + 1`) during a single untraced
#    `synthInstance` query (with `hasTrace == false`, `TransparencyMode.instances`).
# 2. Compares official Lean v4.36.0 against PaperLean on BOTH:
#    - individual `Meta.synthInstance` query heartbeats (measured via `IO.getNumHeartbeats`),
#    - whole-declaration heartbeats, and
#    - tight `synthInstance.maxHeartbeats` passing at the budget official Lean accepts.
#    Published 0.2.5 (without `instantiateValueLevelParams` memoization in `unfoldDefaultProj?`)
#    exceeds official's query heartbeats and fails at the tight limit; fixed PaperLean stays <=
#    official on both query and declaration heartbeats and passes the tight limit.
# 3. Verifies `PAPERLEAN_PROJ_ORACLE=1` reports zero projection mismatches on the exact same file.

case "$(uname -s)" in Linux|Darwin) ;; *) return 0 ;; esac

cd "$TMP_DIR"
unset PAPERLEAN_DATA PAPERLEAN_DATA_ID LEAN_OLEAN_PACK LEAN_IMPORT_IMAGE PAPERLEAN_NATIVE_LIBS
unset PAPERLEAN_HEARTBEATS PAPERLEAN_HEARTBEATS_FILE PAPERLEAN_HEARTBEATS_KEY
ROOT="$(pwd -P)"

OFFICIAL_LEAN="${PAPERLEAN_OFFICIAL_LEAN:-}"
if [ -z "$OFFICIAL_LEAN" ]; then
  if [ -n "${OFFICIAL_LEAN_TOOLCHAIN:-}" ] && [ -x "$OFFICIAL_LEAN_TOOLCHAIN/bin/lean" ]; then
    OFFICIAL_LEAN="$OFFICIAL_LEAN_TOOLCHAIN/bin/lean"
  elif [ -x "${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.36.0/bin/lean" ]; then
    OFFICIAL_LEAN="${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.36.0/bin/lean"
  fi
fi
[ -x "$OFFICIAL_LEAN" ] || fail "official Lean v4.36.0 not found"
OFF_PREFIX="$(python3 -I -c 'import os,sys; print(os.path.realpath(sys.argv[1]))' "$(env -u LD_LIBRARY_PATH -u DYLD_LIBRARY_PATH -u LEAN_SYSROOT -u LEAN_PATH "$OFFICIAL_LEAN" --print-prefix)")"

# Generate PolyProj.lean with a large balanced universe-polymorphic `payload` tree (depth 8 = 255
# distinct `PProd` nodes + 256 distinct `ULift.{u} (Fin k)` leaves, preventing DAG collapsing)
# projected 55 times inside a single untraced `synthInstance` query.
python3 -I - "$ROOT/PolyProj.lean" <<'PY'
import pathlib, sys
def tree(lvl, depth, tag=0):
    if depth == 0:
        return f"ULift.{{{lvl}}} (Fin {tag + 1})"
    return f"PProd ({tree(lvl, depth - 1, tag * 2)}) ({tree(lvl, depth - 1, tag * 2 + 1)})"

payload_u = tree("u", 8)
payload_u1 = tree("u + 1", 8)

src = f"""import Lean

universe u

structure PolyBox (α : Type u) (_k : Nat) where
  tag : Nat
  payload : α → Type u
  aux1 : Type u
  aux2 : Type u

-- Large universe-polymorphic expression in `payload`: if `unfoldDefaultProj?` fails to populate
-- `Core.State.cache.instLevelValue`, every projection of `.payload` at a non-identity universe
-- level (`u + 1`) re-runs `instantiateLevelParams` over this entire polymorphic term tree during
-- `synthInstance` and burns unbounded extra heartbeats.
@[reducible] def polyInst (α : Type u) (_k : Nat) : PolyBox α _k where
  tag := 0
  payload := fun _ => {payload_u}
  aux1 := PProd (ULift.{{u}} Nat) (ULift.{{u}} Bool)
  aux2 := PProd (ULift.{{u}} Bool) (ULift.{{u}} Nat)

abbrev TargetPayload : Type (u + 1) :=
  {payload_u1}

class CheckEq (A B : Type (u + 1)) : Prop where
  ok : True

instance instCheckEq (A : Type (u + 1)) : CheckEq A A := ⟨trivial⟩

class CheckStep (α : Type (u + 1)) (x : α) (n : Nat) : Prop where
  ok : True

-- At every step `n`, `instCheckSucc` spawns a `CheckEq` subgoal comparing
-- `((polyInst.{{u + 1}} α n).2 x)` against `TargetPayload.{{u}}`.
-- Because `polyInst.{{u + 1}} α n` depends on both the fvar `α` and the distinct `n`,
-- `whnfCache` misses on every step, forcing `isDefEq` inside `synthInstance` to call
-- `whnfCore` (.proj) -> `whnfProjImp` -> `unfoldDefaultProj?` on `polyInst.{{u + 1}}`
-- 120 times in one query.
instance instCheckZero (α : Type (u + 1)) (x : α) :
    CheckStep α x 0 := ⟨trivial⟩

instance instCheckSucc (α : Type (u + 1)) (x : α) (n : Nat)
    [CheckEq ((polyInst.{{u + 1}} α n).2 x) TargetPayload.{{u}}]
    [CheckStep α x n] :
    CheckStep α x (n + 1) := ⟨trivial⟩

open Lean Elab Command Meta in
elab "#measure_poly_synth " n:num : command => do
  let declStart ← IO.getNumHeartbeats
  liftTermElabM do
    let uLvl := Level.param `u
    let u1 := Level.succ uLvl
    let αTy := mkSort (.succ u1)
    withLocalDeclD `α αTy fun α =>
      withLocalDeclD `x α fun x => do
        let goal := mkApp3 (mkConst ``CheckStep [uLvl]) α x (mkNatLit n.getNat)
        let qStart ← IO.getNumHeartbeats
        let _ ← Meta.synthInstance goal
        let qUsed := (← IO.getNumHeartbeats) - qStart
        IO.println s!"QUERY_HB={{qUsed}}"
  let declUsed := (← IO.getNumHeartbeats) - declStart
  IO.println s!"DECL_HB={{declUsed}}"

set_option Elab.async false in
#measure_poly_synth 55

theorem poly_synth_direct (α : Type (u + 1)) (x : α) :
    CheckStep α x 55 :=
  inferInstance
"""
pathlib.Path(sys.argv[1]).write_text(src)
PY

# 1. Run official Lean v4.36.0 cleanly (isolated env, no PaperLean runtime).
mkdir -p "$ROOT/off_lib" "$ROOT/pl_lib"
env -u LD_LIBRARY_PATH -u DYLD_LIBRARY_PATH -u LEAN_SYSROOT -u LEAN_PATH -u ELAN_TOOLCHAIN \
  LEAN_SYSROOT="$OFF_PREFIX" \
  LD_LIBRARY_PATH="$OFF_PREFIX/lib/lean:$OFF_PREFIX/lib" \
  "$OFFICIAL_LEAN" -R "$ROOT" -o "$ROOT/off_lib/PolyProj.olean" "$ROOT/PolyProj.lean" \
  >"$ROOT/off.out" 2>"$ROOT/off.err" || fail "official Lean failed: $(cat "$ROOT/off.out") $(cat "$ROOT/off.err")"

# 2. Run PaperLean (untraced, bare binary).
lean -R "$ROOT" -o "$ROOT/pl_lib/PolyProj.olean" "$ROOT/PolyProj.lean" \
  >"$ROOT/pl.out" 2>"$ROOT/pl.err" || fail "PaperLean failed: $(cat "$ROOT/pl.out") $(cat "$ROOT/pl.err")"

# 3. Verify PaperLean single-query AND declaration heartbeats are <= official Lean's!
python3 -I - "$ROOT/off.out" "$ROOT/pl.out" <<'PY'
import re, sys
def parse(p):
    txt = open(p).read()
    q = int(re.search(r"QUERY_HB=(\d+)", txt).group(1))
    d = int(re.search(r"DECL_HB=(\d+)", txt).group(1))
    return q, d
oq, od = parse(sys.argv[1])
pq, pd = parse(sys.argv[2])
print(f"PolyProj: official query={oq} decl={od}; paperlean query={pq} decl={pd}; query_ratio={pq/oq:.4f} decl_ratio={pd/od:.4f}")
assert pq <= oq, f"PaperLean synthInstance query heartbeats ({pq}) exceeded official ({oq})!"
assert pd <= od, f"PaperLean declaration heartbeats ({pd}) exceeded official ({od})!"
print("WHNF-PROJ-QUERY-HB-LE-OFFICIAL-OK")
PY

# 4. Verify tight synthInstance.maxHeartbeats just above official's exact query count passes in BOTH!
TIGHT_LIMIT="$(python3 -I - "$ROOT/off.out" <<'PY'
import math, re, sys
oq = int(re.search(r"QUERY_HB=(\d+)", open(sys.argv[1]).read()).group(1))
# Tight budget: ceiling to next 1000-unit + 2% headroom (at least 100 units)
print(math.ceil(oq / 1000) + max(100, int(oq / 50000)))
PY
)"
cat > "$ROOT/PolyProjTight.lean" <<END
import PolyProj
universe u
set_option synthInstance.maxHeartbeats ${TIGHT_LIMIT} in
theorem poly_synth_tight (α : Type (u + 1)) (x : α) :
    CheckStep α x 55 :=
  inferInstance
END
env -u LD_LIBRARY_PATH -u DYLD_LIBRARY_PATH -u LEAN_SYSROOT -u LEAN_PATH -u ELAN_TOOLCHAIN \
  LEAN_SYSROOT="$OFF_PREFIX" \
  LEAN_PATH="$ROOT/off_lib:$OFF_PREFIX/lib/lean" \
  LD_LIBRARY_PATH="$OFF_PREFIX/lib/lean:$OFF_PREFIX/lib" \
  "$OFFICIAL_LEAN" -R "$ROOT" -o "$ROOT/off_lib/PolyProjTight.olean" "$ROOT/PolyProjTight.lean" \
  || fail "official Lean failed at tight limit ${TIGHT_LIMIT}"
LEAN_PATH="$ROOT/pl_lib" \
  lean -R "$ROOT" -o "$ROOT/pl_lib/PolyProjTight.olean" "$ROOT/PolyProjTight.lean" \
  || fail "PaperLean failed at tight limit ${TIGHT_LIMIT} where official Lean passed!"

# 5. Verify PAPERLEAN_PROJ_ORACLE=1 passes cleanly on PolyProj.
PAPERLEAN_PROJ_ORACLE=1 lean -R "$ROOT" -o "$ROOT/PolyProj.oracle.olean" "$ROOT/PolyProj.lean" \
  >"$ROOT/oracle.out" 2>"$ROOT/oracle.err" || fail "PAPERLEAN_PROJ_ORACLE failed: $(cat "$ROOT/oracle.err")"
grep -q "PAPERLEAN_PROJ_ORACLE:" "$ROOT/oracle.err" || fail "expected PAPERLEAN_PROJ_ORACLE log, got: $(cat "$ROOT/oracle.err")"

# 6. Caught-timeout `try`/`first` semantics regression (both directions):
#    - At `TIGHT_LIMIT` (where official succeeds in branch 1), BOTH official and PaperLean MUST take
#      branch 1 (`1`), whereas unfixed 0.2.5 timed out and fell through to branch 2 (`2`).
#    - At `synthInstance.maxHeartbeats 1` (where official times out in branch 1 and catches it),
#      BOTH official and PaperLean MUST take branch 2 (`2`), confirming limits are not inflated.
cat > "$ROOT/PolyProjTryFirst.lean" <<END
import PolyProj
universe u

open Lean Elab Tactic Meta in
elab "synth_goal" : tactic => do
  let g ← getMainGoal
  let inst ← Meta.synthInstance (← g.getType)
  g.assign inst

set_option synthInstance.maxHeartbeats ${TIGHT_LIMIT} in
def pickTight (α : Type (u + 1)) (x : α) : Nat := by
  first
  | refine (fun (_ : CheckStep α x 55) => 1) ?_
    synth_goal
  | exact 2

theorem pickTight_eq (α : Type (u + 1)) (x : α) : pickTight α x = 1 := rfl

-- Use a distinct goal (54 vs 55) so Lean v4.36.0 cross-command synthInstance cache misses
-- and synthInstance.maxHeartbeats 1 genuinely triggers a caught timeout in branch 1.
set_option synthInstance.maxHeartbeats 1 in
def pickCaughtTimeout (α : Type (u + 1)) (x : α) : Nat := by
  first
  | refine (fun (_ : CheckStep α x 54) => 1) ?_
    synth_goal
  | exact 2

theorem pickCaughtTimeout_eq (α : Type (u + 1)) (x : α) : pickCaughtTimeout α x = 2 := rfl
END
env -u LD_LIBRARY_PATH -u DYLD_LIBRARY_PATH -u LEAN_SYSROOT -u LEAN_PATH -u ELAN_TOOLCHAIN \
  LEAN_SYSROOT="$OFF_PREFIX" \
  LEAN_PATH="$ROOT/off_lib:$OFF_PREFIX/lib/lean" \
  LD_LIBRARY_PATH="$OFF_PREFIX/lib/lean:$OFF_PREFIX/lib" \
  "$OFFICIAL_LEAN" -R "$ROOT" -o "$ROOT/off_lib/PolyProjTryFirst.olean" "$ROOT/PolyProjTryFirst.lean" \
  || fail "official Lean failed caught-timeout try/first regression"
LEAN_PATH="$ROOT/pl_lib" \
  lean -R "$ROOT" -o "$ROOT/pl_lib/PolyProjTryFirst.olean" "$ROOT/PolyProjTryFirst.lean" \
  || fail "PaperLean diverged from official Lean on caught-timeout try/first regression!"
echo "WHNF-PROJ-TRY-FIRST-OK"
echo "WHNF-PROJ-HEARTBEATS-ALL-OK (tight_limit=${TIGHT_LIMIT})"
