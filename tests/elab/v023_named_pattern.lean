import Lean

open Lean Elab Term

-- The named pattern's elaborator is registered as official Lean v4.36.0 registers it: under the parser's kind
-- `Lean.Parser.Term.namedPattern`, not under a bare `namedPattern` kind. (PaperLean 0.2.3 to 0.2.4 registered it under a
-- bare kind of its own, for its rc3 bootstrap; `Lean/Elab/App.lean` is upstream's again, and `builtin_tables_public.sh`
-- compares all of the builtin tables with official Lean's.) Official Lean v4.36.0 gives no output on this file either.
run_meta do
  let env ← getEnv
  let atom := `Lean.Elab.Term.elabNamedPattern
  let registered (key : Name) :=
    (termElabAttribute.getEntries env key).any (fun e => e.declName == atom)
  unless registered `Lean.Parser.Term.namedPattern && !registered `namedPattern do
    throwError "the named pattern elaborator is not registered as official Lean v4.36.0 registers it"
