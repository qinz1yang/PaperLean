# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Tests persistent image-state replay (`src/paperlean/import_state.cpp`): verifies
# `PAPERLEAN_IMPORT=check` against a prepared import image, `leakEnv := false` transient imports,
# and an early-exit error path with untaken prefetched image states.

WS="$(cd "$TMP_DIR" && pwd -P)/ws"
CACHE="$(cd "$TMP_DIR" && pwd -P)/cache"
mkdir -p "$TMP_DIR/dep/Dep" "$WS/Root" "$CACHE"
export PAPERLEAN_CACHE_DIR="$CACHE"

cat > "$TMP_DIR/dep/lakefile.toml" <<'EOF'
name = "dep"
defaultTargets = ["Dep"]
[[lean_lib]]
name = "Dep"
EOF
cat > "$TMP_DIR/dep/Dep.lean" <<'EOF'
import Dep.A
import Dep.B
EOF
cat > "$TMP_DIR/dep/Dep/A.lean" <<'EOF'
@[simp] theorem a_add_zero (n : Nat) : n + 0 = n := Nat.add_zero n
class MyCls (α : Type) where val : α
instance : MyCls Nat := ⟨42⟩
EOF
cat > "$TMP_DIR/dep/Dep/B.lean" <<'EOF'
import Dep.A
@[simp] theorem b_zero_add (n : Nat) : 0 + n = n := Nat.zero_add n
instance : MyCls Bool := ⟨true⟩
EOF

cd "$WS"
cat > lakefile.toml <<'EOF'
name = "root"
defaultTargets = ["Root"]
[[require]]
name = "dep"
path = "../dep"
[[lean_lib]]
name = "Root"
EOF
cat > Root.lean <<'EOF'
import Dep
theorem use_ab (n : Nat) : 0 + (n + 0) = n := by simp
example : MyCls.val = (42 : Nat) := rfl
EOF
cat > FailInit.lean <<'EOF'
import Dep
initialize do
  throw (IO.userError "intentional init failure for untaken prefetch test")
EOF
cat > ImportFailInit.lean <<'EOF'
import FailInit
def x : Nat := 1
EOF
cat > TransientImport.lean <<'EOF'
import Lean
open Lean
unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Dep }] {} (trustLevel := 0) (loadExts := true) (leakEnv := false)
  if (env.find? `a_add_zero).isNone then
    throw <| IO.userError "missing a_add_zero"
  IO.println "TRANSIENT_OK"
EOF

lake build dep || fail "lake build dep"
paperlean prepare --no-native || fail "paperlean prepare --no-native"

mkdir -p out_plain out_prep
lake env lean -R . -o out_plain/Root.olean Root.lean || fail "plain Root.lean"
PAPERLEAN_IMPORT=check paperlean env -- lean -R . -o out_prep/Root.olean Root.lean || fail "prepared Root.lean PAPERLEAN_IMPORT=check"
cmp -s out_plain/Root.olean out_prep/Root.olean || fail "Root.olean differs between plain and prepared persistent replay"

paperlean env -- lean --run TransientImport.lean > trans.out || fail "TransientImport failed"
grep -q "TRANSIENT_OK" trans.out || fail "missing TRANSIENT_OK"

paperlean env -- lean -R . -o out_prep/FailInit.olean FailInit.lean || fail "compile FailInit"
if LEAN_PATH="$WS/out_prep:$(lake env printenv LEAN_PATH)" paperlean env -- lean -R . -o out_prep/ImportFailInit.olean ImportFailInit.lean > failinit.out 2>&1; then
  fail "ImportFailInit unexpectedly succeeded"
fi
grep -q "intentional init failure" failinit.out || fail "expected init failure message: $(cat failinit.out)"
