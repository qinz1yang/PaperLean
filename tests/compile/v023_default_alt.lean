module
import all Lean.Compiler.LCNF.Simp.DefaultAlt
import Lean.Compiler.LCNF.AlphaEqv
import Lean.Compiler.LCNF.Simp.SimpM

open Lean Compiler LCNF

def body (tag serial : Nat) : Code .pure :=
  let x : FVarId := ⟨.num `local serial⟩
  .let { fvarId := x, binderName := .num `value serial,
         type := mkConst ``Nat, value := .lit (.nat tag) } (.return x)

def alternatives (tags : Array Nat) : Array (Alt .pure) :=
  tags.zipIdx.map fun (tag, i) => .alt (.num `Constructor i) #[] (body tag i)

/-
Re-targeted to Lean v4.36.0. PaperLean 0.2.3 chose the default arm by `Simp.getMaxOccs`, the first of the alternatives
that most others are alpha-equivalent to, and this fixture compared it with a quadratic reference. v4.36.0's
`Simp.addDefaultAlt` (upstream's: `Lean/Compiler/LCNF/Simp/DefaultAlt.lean` is byte-identical to official Lean's
here) has no such function: its root arm is the existing default arm if there is one, else the first alternative
without used parameters, and the alternatives alpha-equivalent to it become the `default` arm. The production code
that this fixture runs is that function, against a reference of that rule.
-/

/-- The rule of `addDefaultAlt` for alternatives without parameters and without a default arm: the root is the first
alternative, the alternatives alpha-equivalent to it are replaced by the one `default` arm that holds its code. -/
def reference (alts : Array (Alt .pure)) : Array (Alt .pure) × Bool := Id.run do
  if alts.size <= 1 then return (alts, false)
  let root := alts[0]!
  let mut different := #[]
  let mut equivalent := false
  for alt in alts[1:] do
    if Code.alphaEqv alt.getCode root.getCode then equivalent := true
    else different := different.push alt
  if !equivalent then return (alts, false)
  return (different.push (.default root.getCode), true)

def sameCode (a b : Array (Alt .pure)) : Bool :=
  a.size == b.size && (a.zip b).all fun (x, y) =>
    (match x, y with
      | .alt c _ _, .alt c' _ _ => c == c'
      | .default _, .default _ => true
      | _, _ => false) && Code.alphaEqv x.getCode y.getCode

def words : Nat → List (Array Nat)
  | 0 => [#[]]
  | n+1 => (words n).flatMap fun xs => [xs.push 0, xs.push 1, xs.push 2]

/-- `addDefaultAlt` run as the simplifier runs it, on a fixture without an environment (it reads none): the
alternatives after it, and whether it marked the code as simplified. -/
def addDefaultAlt (alts : Array (Alt .pure)) : IO (Array (Alt .pure) × Bool) := do
  let ctx : Core.Context := { fileName := "<fixture>", fileMap := default }
  let ((r, st), _) ← (CompilerM.run
      ((((Lean.Compiler.LCNF.Simp.addDefaultAlt alts).run { declName := `fixture }).run {}).run {}))
    |>.toIO ctx { env := ← mkEmptyEnvironment }
  return (r, st.simplified)

public def main : IO Unit := do
  unless Code.alphaEqv (body 7 1) (body 7 99) do
    throw <| IO.userError "fixture did not exercise alpha-renamed bindings"
  let mut changed := 0
  let mut total := 0
  for n in [1, 2, 3, 4, 5, 6, 7] do
    for tags in words n do
      let alts := alternatives tags
      let (expected, equivalent) := reference alts
      let (actual, simplified) ← addDefaultAlt alts
      unless simplified == equivalent && sameCode actual expected do
        throw <| IO.userError s!"production default arm changed: {tags}"
      total := total + 1
      if equivalent then changed := changed + 1
  -- (the fixture must exercise both cases: some alternatives collapse into a default arm, some do not)
  unless changed > 0 && changed < total do
    throw <| IO.userError "fixture did not exercise both cases"
  IO.println "production default-arm winner passed"
