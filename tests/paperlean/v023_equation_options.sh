# Equation lemmas: their statements must be official Lean's.
# Since Lean v4.36.0 (#15499) the statement of a generated equation lemma depends only on its definition:
# it is computed once, with the options in effect at the definition, whoever asks first and under which
# options. PaperLean takes that code from upstream, so for every producer setting, reader setting, thread
# count and mix of compilers, the statements PaperLean's `lean` gives must be the ones official Lean gives.
# (0.2.3/0.2.4 had their own deterministic policy for rc3's race; this test replaces its checks of that policy.)
# Official v4.36.0 does not generate every equation for every reader: a reader running with the default
# `backward.isDefEq.respectTransparency.types=true` fails to generate `Walk.deferred`'s equations in the structural
# variant (its definition has no `set_option` override and the producer never requests them), whichever options the
# producer was compiled with; a reader with `=false` generates them. `Dump` records such an exception in its output
# instead of stopping, so the comparison covers it too (both compilers must fail with the same message), and the
# exceptions allowed are only that declaration's.
official="${OFFICIAL_LEAN_TOOLCHAIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0}/bin/lean"
[ -x "$official" ] || fail "official Lean not found: $official"
src="$TEST_DIR/paperlean/equation_options"
compile () {  # compile <official|paperlean> <jobs> <args...>
  local who=$1 jobs=$2; shift 2
  if [ "$who" = official ]; then run env -u LEAN_SYSROOT "$official" -j1 "$@"; else run lean "-j$jobs" "$@"; fi
}
cat > "$TMP_DIR/Dump.lean" <<'EOF'
module
public import Deferred
public import Eliminate
public import LegacyWF
import Lean
open Lean Meta
set_option pp.all true
run_meta do
  for d in [``Walk.drop, ``Walk.copy, ``Walk.getVert, ``Walk.deferred, ``Walk.legacyWF, ``V.drop,
      ``V.push, ``V.product, ``V.project, ``V.delayed, ``V.repeated, ``V.choose, ``V.chooseAgain,
      ``V.chooseRel, ``V.choosePred, ``V.chooseType, ``V.handler] do
    -- A failure is part of the output: whatever v4.36.0 cannot generate, PaperLean must fail on the same way.
    try
      let some eqs ← getEqnsFor? d | logInfo m!"{d}: no equations"
      for e in eqs do
        logInfo m!"{e} : {(← getConstInfo e).type}"
      if let some u ← getUnfoldEqnFor? d then
        logInfo m!"{u} : {(← getConstInfo u).type}"
    catch ex => logInfo m!"{d}: exception: {ex.toMessageData}"
EOF
# producers: Equations, Deferred (structural or well-founded), Finish, Eliminate, LegacyWF
produce () {  # produce <dir> <variant> <compiler> <jobs> <option args...>
  local dir=$1 variant=$2 who=$3 jobs=$4; shift 4
  mkdir -p "$dir"; cd "$dir"
  cp "$src"/{Equations,Finish,Eliminate,LegacyWF}.lean .
  if [ "$variant" = wf ]; then cp "$src/DeferredWF.lean" Deferred.lean; else cp "$src/Deferred.lean" .; fi
  export LEAN_PATH="$dir"
  for mod in Equations Deferred Finish Eliminate LegacyWF; do compile "$who" "$jobs" "$@" -o "$mod.olean" "$mod.lean"; done
}
for variant in structural wf; do
  for popt in default permissive; do
    pargs=(); [ "$popt" = permissive ] && pargs=(-Dbackward.isDefEq.respectTransparency.types=false)
    for prod in official paperlean; do
      produce "$TMP_DIR/$variant-$popt-$prod" "$variant" "$prod" 4 "${pargs[@]}"
    done
    for ropt in true false; do
      ref=""
      for prod in official paperlean; do
        for cons in official paperlean; do
          cd "$TMP_DIR/$variant-$popt-$prod"; export LEAN_PATH="$PWD"
          out="$TMP_DIR/$variant-$popt-$prod-$cons-$ropt.out"
          if [ "$cons" = official ]; then
            env -u LEAN_SYSROOT "$official" -j1 "-Dbackward.isDefEq.respectTransparency.types=$ropt" "$TMP_DIR/Dump.lean" > "$out" 2>&1 \
              || { cat "$out"; fail "official consumer failed ($variant/$popt/$prod/$ropt)"; }
          else
            lean -j4 "-Dbackward.isDefEq.respectTransparency.types=$ropt" "$TMP_DIR/Dump.lean" > "$out" 2>&1 \
              || { cat "$out"; fail "PaperLean consumer failed ($variant/$popt/$prod/$ropt)"; }
          fi
          grep -q ' : ' "$out" || { cat "$out"; fail "no equations dumped ($variant/$popt/$prod/$cons/$ropt)"; }
          unexpected="$(grep ': exception: ' "$out" | grep -v '^Walk\.deferred: exception: ' || true)"
          [ -z "$unexpected" ] || { cat "$out"; fail "unexpected equation failure ($variant/$popt/$prod/$cons/$ropt)"; }
          if [ -z "$ref" ]; then ref=$out
          elif ! cmp -s "$ref" "$out"; then
            diff "$ref" "$out" | head -40
            fail "equation statements differ from official's: $variant, producer $popt by $prod, reader $ropt by $cons"
          fi
        done
      done
    done
  done
done

# A unary well-founded function in a file that also requests its equations (one realization context
# before the general mutual-definition path): the same output from both compilers, at 1 and 4 threads.
dir="$TMP_DIR/local-wf"; mkdir -p "$dir"; cd "$dir"; cp "$src/LocalWF.lean" .; export LEAN_PATH="$dir"
env -u LEAN_SYSROOT "$official" -j1 LocalWF.lean > official.out 2>&1 || { cat official.out; fail "official LocalWF failed"; }
for jobs in 1 4; do
  lean "-j$jobs" LocalWF.lean > "pl-$jobs.out" 2>&1 || { cat "pl-$jobs.out"; fail "PaperLean LocalWF failed at -j$jobs"; }
  cmp -s official.out "pl-$jobs.out" || { diff official.out "pl-$jobs.out"; fail "LocalWF output differs at -j$jobs"; }
done

# A private dependency of Eqns can change where downstream option references point: the complete
# `.ilean` index must be official Lean's at the same source path.
dir="$TMP_DIR/navigation"; mkdir -p "$dir"; cd "$dir"; cp "$src/OptionReferences.lean" .; export LEAN_PATH="$dir"
run env -u LEAN_SYSROOT "$official" -i official.ilean OptionReferences.lean
run lean -i candidate.ilean OptionReferences.lean
run cmp official.ilean candidate.ilean
