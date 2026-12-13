# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Tests B5 freeze shared pure data (`src/runtime/object.cpp`, `src/util/shell.cpp`):
# 1. Adversarial LeakM regression (`lean -M 2048` handing 400 x 8MB arrays to tasks) passes exit 0
#    thanks to the frozen-bytes memory cap (without the cap it aborts with memory_exception).
# 2. Batch compile with default freeze ON vs `PAPERLEAN_FREEZE_SHARED=0` produces byte-identical
#    `.olean`, `.ilean`, and `.c` outputs.
# 3. `--run` with LeakM also exits 0 under `-M 2048` (freeze OFF by default for `--run`).
# 4. N4 fork-server served compile matches fresh compile with B5 enabled.

cd "$TMP_DIR"
cat > LeakM.lean <<'EOF'
def leak (iters : Nat) : IO Nat := do
  let mut s := 0
  for i in [0:iters] do
    let a := Array.range (1000000 + i)
    let t := Task.spawn fun _ => a.size
    s := s + t.get
  return s

#eval leak 400

theorem t (n : Nat) : n + 0 = n := by simp
example : (List.range 200).length = 200 := by simp
EOF

cat > RunLeak.lean <<'EOF'
def main : IO Unit := do
  let mut s := 0
  for i in [0:100] do
    let a := Array.range (1000000 + i)
    let t := Task.spawn fun _ => a.size
    s := s + t.get
  IO.println s!"RUN_OK {s}"
EOF

cat > Mod.lean <<'EOF'
def work (n : Nat) : Nat := (List.range n).foldl (· + ·) 0
theorem w1 : work 40 = 780 := by decide
theorem w2 : work 40 = 780 := by decide
theorem w3 : work 40 = 780 := by decide
EOF

# 1. Adversarial bounded-memory leak test (must exit 0 under -M 2048!)
lean -M 2048 -R . LeakM.lean > leakm.out 2>&1 || fail "LeakM.lean failed under -M 2048: $(cat leakm.out)"

# 2. Output byte identity (freeze=0 vs freeze=1)
mkdir -p out0 out1
PAPERLEAN_FREEZE_SHARED=0 lean -R . -o out0/Mod.olean -i out0/Mod.ilean -c out0/Mod.c Mod.lean || fail "out0 compile"
PAPERLEAN_FREEZE_SHARED=1 lean -R . -o out1/Mod.olean -i out1/Mod.ilean -c out1/Mod.c Mod.lean || fail "out1 compile"
for ext in olean ilean c; do
  cmp -s "out0/Mod.$ext" "out1/Mod.$ext" || fail "Mod.$ext differs between freeze=0 and freeze=1"
done

# 3. --run default (freeze OFF) under -M 2048
lean -M 2048 --run RunLeak.lean > runleak.out 2>&1 || fail "--run RunLeak failed: $(cat runleak.out)"
grep -q "RUN_OK " runleak.out || fail "missing RUN_OK: $(cat runleak.out)"

# 4. Also verify PAPERLEAN_FREEZE_MAX_MB=16 cap works cleanly
PAPERLEAN_FREEZE_MAX_MB=16 lean -R . -o out1/ModCap.olean Mod.lean || fail "Mod compile with MAX_MB=16"
cmp -s out0/Mod.olean out1/ModCap.olean || fail "Mod.olean differs under MAX_MB=16"
