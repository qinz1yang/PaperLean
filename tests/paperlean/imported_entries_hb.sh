# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Focused regression for `PersistentEnvExtension.getImportedEntries` avoiding per-call `Inhabited`
# state allocations on `getReducibilityStatus` and `TagDeclarationExtension.isTagged` (`isProtected`).
# Before the fix, every call constructed `instInhabitedPersistentEnvExtensionState` (at least one
# raw heartbeat per call even on warm cache hits); after the fix, warm calls allocate 0 extra
# heartbeats relative to an identical control loop.

case "$(uname -s)" in Linux|Darwin) ;; *) return 0 ;; esac

cd "$TMP_DIR"
unset PAPERLEAN_DATA PAPERLEAN_DATA_ID LEAN_OLEAN_PACK LEAN_IMPORT_IMAGE PAPERLEAN_NATIVE_LIBS
unset PAPERLEAN_HEARTBEATS PAPERLEAN_HEARTBEATS_FILE PAPERLEAN_HEARTBEATS_KEY
ROOT="$(pwd -P)"

python3 -I - "$ROOT/Dep.lean" <<'PY'
import pathlib, sys
lines = ["namespace Dep"]
for i in range(64):
    lines.append(f"@[reducible] def r{i} : Nat := {i}")
for i in range(16):
    lines.append(f"def s{i} : Nat := {i}")
for i in range(16):
    lines.append(f"protected def p{i} : Nat := {i}")
lines.append("end Dep")
pathlib.Path(sys.argv[1]).write_text("\n".join(lines) + "\n")
PY

run lean -o "$ROOT/Dep.olean" "$ROOT/Dep.lean"

cat > "$ROOT/Check.lean" <<'EOF'
import Lean
import Dep
open Lean

def redNames : Array Name :=
  (Array.range 64).map fun i => Name.mkStr2 "Dep" s!"r{i}"

def semiNames : Array Name :=
  (Array.range 16).map fun i => Name.mkStr2 "Dep" s!"s{i}"

def protNames : Array Name :=
  (Array.range 16).map fun i => Name.mkStr2 "Dep" s!"p{i}"

@[noinline] def checkRed (env : Environment) (ns : Array Name) (iters : Nat) : IO Nat := do
  let mut acc := 0
  for _ in [:iters] do
    for n in ns do
      if getReducibilityStatusCore env n == .reducible then
        acc := acc + 1
  return acc

@[noinline] def checkProt (env : Environment) (ns : Array Name) (iters : Nat) : IO Nat := do
  let mut acc := 0
  for _ in [:iters] do
    for n in ns do
      if isProtected env n then
        acc := acc + 1
  return acc

@[noinline] def checkCtrl (ns : Array Name) (iters : Nat) : IO Nat := do
  let mut acc := 0
  for _ in [:iters] do
    for n in ns do
      if n != .anonymous then
        acc := acc + 1
  return acc

run_meta do
  let env ← getEnv
  -- Measure cold-miss + functional check first (exercises both getImportedEntries and miss path)
  let hc0 ← IO.getNumHeartbeats
  for n in redNames do
    unless getReducibilityStatusCore env n == .reducible do
      throwError "expected reducible: {n}"
  for n in semiNames do
    unless getReducibilityStatusCore env n == .semireducible do
      throwError "expected semireducible: {n}"
  for n in protNames do
    unless isProtected env n do
      throwError "expected protected: {n}"
  let hc1 ← IO.getNumHeartbeats
  let coldHb := hc1 - hc0
  -- Warm the per-thread lookup caches
  let w1 ← checkRed env redNames 1
  let w2 ← checkProt env protNames 1
  let w3 ← checkCtrl redNames 1
  let w4 ← checkCtrl protNames 1
  unless w1 == 64 && w2 == 16 && w3 == 64 && w4 == 16 do
    throwError "unexpected warmup counts: {w1} {w2} {w3} {w4}"
  -- Measure warm heartbeats (12,800 getReducibilityStatusCore calls + 3,200 isProtected calls)
  let h0 ← IO.getNumHeartbeats
  let a1 ← checkRed env redNames 200
  let h1 ← IO.getNumHeartbeats
  let a2 ← checkCtrl redNames 200
  let h2 ← IO.getNumHeartbeats
  let b1 ← checkProt env protNames 200
  let h3 ← IO.getNumHeartbeats
  let b2 ← checkCtrl protNames 200
  let h4 ← IO.getNumHeartbeats
  unless a1 == 12800 && a2 == 12800 && b1 == 3200 && b2 == 3200 do
    throwError "count mismatch: {a1} {a2} {b1} {b2}"
  let redHb := h1 - h0
  let redCtrl := h2 - h1
  let protHb := h3 - h2
  let protCtrl := h4 - h3
  let redExtra := if redHb >= redCtrl then redHb - redCtrl else 0
  let protExtra := if protHb >= protCtrl then protHb - protCtrl else 0
  IO.println s!"IMPORTED_ENTRIES_HB cold={coldHb} red={redHb} redCtrl={redCtrl} redExtra={redExtra} prot={protHb} protCtrl={protCtrl} protExtra={protExtra}"
  -- Under the IR interpreter, `checkRed` has 4 fixed interpreter allocations/call (51,200) and
  -- `checkProt` has 1 fixed allocation/call (3,200). Without the `getImportedEntries` fix, each
  -- call additionally allocates `Inhabited (PersistentEnvExtensionState ...)` (+2 raw heartbeats/call:
  -- redExtra = 76,800, protExtra = 9,600). Assert the fix eliminates those 2 allocations/call.
  if redExtra > 52000 || protExtra > 3600 then
    throwError "excessive heartbeats in getImportedEntries: redExtra={redExtra} protExtra={protExtra}"
EOF

OUT="$(LEAN_PATH="$ROOT" lean "$ROOT/Check.lean" 2>&1)" || fail "Check.lean failed: $OUT"
printf '%s\n' "$OUT"
printf '%s\n' "$OUT" | grep -q 'IMPORTED_ENTRIES_HB ' || fail "missing IMPORTED_ENTRIES_HB line: $OUT"
