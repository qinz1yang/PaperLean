module
import Lean
open Lean Meta

set_option backward.isDefEq.respectTransparency.types false in
def auditWF (n : Nat) : Nat :=
  if h : n = 0 then 0 else auditWF (n - 1)
termination_by n

private structure Snapshot where
  setting : Bool
  deriving BEq, Hashable, TypeName

-- What a caller and the first realization context see of the definition's transparency option. Since
-- Lean v4.36.0 (#15499) equation statements are computed in the realization context, which has the
-- options of the definition; `v023_equation_options.sh` requires PaperLean to report what official Lean does.
run_meta do
  let n := ``auditWF
  let key := `backward.isDefEq.respectTransparency.types
  let outer ← withEqnOptions n do pure <| (← getOptionsUnrestricted).get key true
  let inner : Snapshot ← realizeValue n (Snapshot.mk true) <| withEqnOptions n do
    pure ⟨(← getOptionsUnrestricted).get key true⟩
  logInfo m!"withEqnOptions: {outer}; realization context: {inner.setting}"
