# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Tests `.ilean` / `.c` overlap beside `.olean` writing (Lean.Elab.Frontend.runFrontendCore,
# Lean.Shell): outputs match the serial profiler-guarded path byte-for-byte, and errors emit no
# output files.

cd "$TMP_DIR"
cat > Mod.lean <<'EOF'
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_three : fact 3 = 6 := rfl

structure Pair (α β : Type) where
  fst : α
  snd : β

def swap {α β : Type} (p : Pair α β) : Pair β α := ⟨p.snd, p.fst⟩
EOF

cat > Bad.lean <<'EOF'
def broken : Nat := "not a nat"
EOF

mkdir -p over prof tprof bad
lean -R . -o over/Mod.olean -i over/Mod.ilean -c over/Mod.c Mod.lean || fail "overlapped compile failed"
lean -R . -Dprofiler=true -o prof/Mod.olean -i prof/Mod.ilean -c prof/Mod.c Mod.lean > prof.out 2>&1 || fail "profiler compile failed"
lean -R . -Dtrace.profiler=true -o tprof/Mod.olean -i tprof/Mod.ilean -c tprof/Mod.c Mod.lean > tprof.out 2>&1 || fail "trace.profiler compile failed"

for ext in olean ilean c; do
  cmp -s "over/Mod.$ext" "prof/Mod.$ext" || fail "Mod.$ext differs between overlapped and -Dprofiler=true"
  cmp -s "over/Mod.$ext" "tprof/Mod.$ext" || fail "Mod.$ext differs between overlapped and -Dtrace.profiler=true"
done

if lean -R . -o bad/Bad.olean -i bad/Bad.ilean -c bad/Bad.c Bad.lean > bad.out 2>&1; then
  fail "Bad.lean unexpectedly succeeded"
fi
for ext in olean ilean c; do
  [ ! -e "bad/Bad.$ext" ] || fail "Bad.$ext was created on compile error"
done
