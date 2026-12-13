# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Release-gate public API parity tests (R1, M1, M3):
# 1. R1 (Real.lean): public IO.FS.realPath on non-directory component must exit 1 with the exact
#    same diagnostic as official Lean v4.36.0.
# 2. M1 (Suggestions.lean): public Lean.LibrarySuggestions.currentFile must exit 1 with the exact
#    same diagnostic as official Lean v4.36.0.
# 3. M3: transient `withImportModules` must not retain `importedNamesRef` / `symbolFrequencyMapRef`
#    entries after `Environment.freeRegions` runs.

cd "$TMP_DIR"

cat > Real.lean <<'EOF'
import Lean
open Lean Elab Command
run_cmd do
  match ← (IO.FS.realPath "Real.lean/child").toBaseIO with
  | .error (.inappropriateType ..) => pure ()
  | .error err => throwError "expected a non-directory component: {err}"
  | .ok _ => throwError "unexpected real path"
EOF

cat > Suggestions.lean <<'EOF'
import Lean.LibrarySuggestions.Basic
import Lean.Elab.Tactic
open Lean Elab Tactic LibrarySuggestions

theorem earlierLocalFact : True := True.intro

example : True := by
  run_tac
    let suggestions ← Lean.LibrarySuggestions.currentFile (← getMainGoal) { filter := fun _ => pure false }
    unless suggestions.isEmpty do
      throwError "excluded premise returned"
  exact True.intro
EOF

OFFICIAL_BIN=""
for cand in "${OFFICIAL_LEAN_TOOLCHAIN:-}/bin/lean" \
            "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"; do
  if [ -n "$cand" ] && [ -x "$cand" ]; then
    OFFICIAL_BIN="$cand"
    break
  fi
done

for src in Real.lean Suggestions.lean; do
  rc_cand=0
  lean -j1 "$src" > "$src.cand.out" 2>&1 || rc_cand=$?
  [ "$rc_cand" -eq 1 ] || fail "candidate $src exited $rc_cand (expected 1): $(cat "$src.cand.out")"
  if [ "$src" = "Real.lean" ]; then
    grep -q "expected a non-directory component: no such file or directory (error code: 2)" "$src.cand.out" \
      || fail "candidate Real.lean wrong diagnostic: $(cat "$src.cand.out")"
  else
    grep -q "excluded premise returned" "$src.cand.out" \
      || fail "candidate Suggestions.lean wrong diagnostic: $(cat "$src.cand.out")"
  fi
  if [ -n "$OFFICIAL_BIN" ]; then
    rc_off=0
    env -u LEAN_PATH -u LEAN_SYSROOT -u LD_LIBRARY_PATH -u PAPERLEAN_ACCELERATE \
        -u LEAN_OLEAN_PACK -u LEAN_IMPORT_IMAGE -u PAPERLEAN_NATIVE_LIBS -u PAPERLEAN_DATA \
        "$OFFICIAL_BIN" -j1 "$src" > "$src.off.out" 2>&1 || rc_off=$?
    [ "$rc_off" -eq 1 ] || fail "official $src exited $rc_off (expected 1)"
    cmp -s "$src.off.out" "$src.cand.out" \
      || fail "candidate diagnostic for $src differs from official:\n--- official ---\n$(cat "$src.off.out")\n--- candidate ---\n$(cat "$src.cand.out")"
    echo "PARITY-OK $src (official rc=$rc_off == candidate rc=$rc_cand, diagnostics byte-identical)"
  else
    echo "CANDIDATE-OK $src (rc=$rc_cand)"
  fi
done

# M3: transient `withImportModules` must release LibrarySuggestions KeyedCache entries on freeRegions
cat > M3Transient.lean <<'EOF'
module
public import Lean
import all Lean.LibrarySuggestions.SymbolFrequency
open Lean LibrarySuggestions

public unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  withImportModules #[{ module := `Init }] {} fun env => do
    let arr ← (importedNames env).toIO' { fileName := "<m3>", fileMap := default } { env }
    if arr.isEmpty then throw <| IO.userError "expected nonempty Init names"
    if (← importedNamesRef.get).isNone then
      throw <| IO.userError "expected importedNamesRef populated inside withImportModules"
  if (← importedNamesRef.get).isSome then
    throw <| IO.userError "M3 regression: importedNamesRef retained transient map after withImportModules!"
  IO.println "M3-TRANSIENT-EVICT-OK"
EOF

lean -j2 --run M3Transient.lean > m3.out 2>&1 || fail "M3Transient failed: $(cat m3.out)"
grep -q "M3-TRANSIENT-EVICT-OK" m3.out || fail "missing M3-TRANSIENT-EVICT-OK: $(cat m3.out)"
