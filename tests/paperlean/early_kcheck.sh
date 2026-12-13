# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Tests dependency-driven early kernel checks (`Lean.AddDecl`, `Lean.Environment.earlyCheckValid`):
# 1. Adversarial RolledBack.lean (paperlean-20221): rolled-back constant `gone` MUST still fail with
#    `(kernel) unknown constant 'gone'`, never silently accepted.
# 2. Adversarial KErr.lean and KErr2.lean (paperlean-20193): kernel rejections, users of rejected
#    declarations, and kernel deterministic timeouts produce byte-identical stdout, stderr, and exit
#    code between `PAPERLEAN_EARLY_KCHECK=0` and `4` (and `delayMs=0` to force early checks).
# 3. Good module with backlogged chain triggers early commits and produces byte-identical `.olean`.

cd "$TMP_DIR"

cat > RolledBack.lean <<'EOF'
import Lean
open Lean Meta

run_meta withoutModifyingEnv do
  addDecl <| .defnDecl { name := `gone, levelParams := [], type := mkConst ``Nat,
                         value := mkNatLit 1, hints := .abbrev, safety := .safe }

theorem slow : (List.range 2500).foldl (· + ·) 0 = 3123750 := by decide +kernel

run_meta do
  let ty := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkConst `gone) (mkNatLit 1)
  let pf := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit 1)
  addDecl <| .thmDecl { name := `baz, levelParams := [], type := ty, value := pf }
EOF

cat > KErr2.lean <<'EOF'
import Lean
open Lean

def nat : Expr := mkConst ``Nat

def slowThm (name : Name) (n : Nat) : Declaration :=
  let lhs := mkApp2 (mkConst ``List.length [0]) nat
    (mkApp3 (mkConst ``List.replicate [0]) nat (mkRawNatLit n) (mkRawNatLit 0))
  .thmDecl { name, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) nat lhs (mkRawNatLit n),
             value := mkApp2 (mkConst ``Eq.refl [1]) nat (mkRawNatLit n) }

def thm (name : Name) (type value : Expr) : Declaration :=
  .thmDecl { name, levelParams := [], type, value }

def defn (name : Name) (type value : Expr) : Declaration :=
  .defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }

def reflThm (name : Name) (lhs : Expr) : Declaration :=
  thm name (mkApp3 (mkConst ``Eq [1]) nat lhs lhs) (mkApp2 (mkConst ``Eq.refl [1]) nat lhs)

run_meta do
  addDecl (slowThm `s1 15000)
  addDecl (thm `b1 (mkConst ``True) (mkConst ``Nat.zero))
  addDecl (thm `u1 (mkConst ``True) (mkConst `b1))
  addDecl (slowThm `s2 10000)
  addDecl (defn `d1 nat (mkConst ``True))
  addDecl (reflThm `u2 (mkConst `d1))
  addDecl (defn `g1 nat (mkRawNatLit 7))
  addDecl (reflThm `u3 (mkConst `g1))
  withOptions (fun o => o.insert `maxHeartbeats (.ofNat 1)) do
    addDecl (slowThm `t1 10000)
  addDecl (reflThm `u4 (mkConst `t1))
  addDecl (slowThm `s3 10000)
  addDecl (thm `b2 (mkConst ``True) (mkConst ``Nat.zero))
  addDecl (slowThm `s4 10000)

#print axioms u1
#print axioms u3
#print axioms s4
EOF

cat > GoodEarly.lean <<'EOF'
import Lean
open Lean

def nat : Expr := mkConst ``Nat

def slowThm (name : Name) (n : Nat) : Declaration :=
  let lhs := mkApp2 (mkConst ``List.length [0]) nat
    (mkApp3 (mkConst ``List.replicate [0]) nat (mkRawNatLit n) (mkRawNatLit 0))
  .thmDecl { name, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) nat lhs (mkRawNatLit n),
             value := mkApp2 (mkConst ``Eq.refl [1]) nat (mkRawNatLit n) }

run_meta do
  addDecl (slowThm `g_s1 25000)
  addDecl (slowThm `g_s2 15000)
  addDecl (slowThm `g_s3 15000)
  addDecl (slowThm `g_s4 15000)
EOF

# 1. RolledBack MUST fail identically with early checks forced (delay=0)
rc0=0; PAPERLEAN_EARLY_KCHECK=0 lean -R . RolledBack.lean > rb0.out 2> rb0.err || rc0=$?
rc4=0; PAPERLEAN_EARLY_KCHECK=4 PAPERLEAN_EARLY_KCHECK_DELAY_MS=0 lean -R . RolledBack.lean > rb4.out 2> rb4.err || rc4=$?
[ "$rc0" -ne 0 ] || fail "RolledBack unexpectedly passed with KCHECK=0"
[ "$rc4" -eq "$rc0" ] || fail "RolledBack exit code diverged: off=$rc0 on=$rc4"
grep -q "unknown constant 'gone'" rb4.out rb4.err || fail "RolledBack missing expected error: $(cat rb4.out rb4.err)"
cmp -s rb0.out rb4.out || fail "RolledBack stdout differs"
cmp -s rb0.err rb4.err || fail "RolledBack stderr differs"

# 2. KErr2 MUST produce byte-identical diagnostics and exit code
rc0=0; PAPERLEAN_EARLY_KCHECK=0 lean -R . KErr2.lean > k0.out 2> k0.err || rc0=$?
rc4=0; PAPERLEAN_EARLY_KCHECK=4 PAPERLEAN_EARLY_KCHECK_DELAY_MS=0 lean -R . KErr2.lean > k4.out 2> k4.err || rc4=$?
[ "$rc0" -ne 0 ] || fail "KErr2 unexpectedly passed with KCHECK=0"
[ "$rc4" -eq "$rc0" ] || fail "KErr2 exit code diverged: off=$rc0 on=$rc4"
cmp -s k0.out k4.out || fail "KErr2 stdout differs"
cmp -s k0.err k4.err || fail "KErr2 stderr differs"

# 3. GoodEarly MUST trigger commit-early and match .olean byte-for-byte
mkdir -p g0 g4
PAPERLEAN_EARLY_KCHECK=0 lean -R . -o g0/GoodEarly.olean -i g0/GoodEarly.ilean GoodEarly.lean || fail "GoodEarly KCHECK=0"
PAPERLEAN_EARLY_KCHECK=4 PAPERLEAN_EARLY_KCHECK_DELAY_MS=0 PAPERLEAN_EARLY_KCHECK_LOG="$TMP_DIR/ek.log" \
  lean -R . -o g4/GoodEarly.olean -i g4/GoodEarly.ilean GoodEarly.lean || fail "GoodEarly KCHECK=4"
cmp -s g0/GoodEarly.olean g4/GoodEarly.olean || fail "GoodEarly.olean differs between KCHECK=0 and 4"
cmp -s g0/GoodEarly.ilean g4/GoodEarly.ilean || fail "GoodEarly.ilean differs between KCHECK=0 and 4"
grep -q "commit-early" "$TMP_DIR/ek.log" || fail "GoodEarly did not trigger commit-early: $(cat "$TMP_DIR/ek.log")"
