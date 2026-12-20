import Init

namespace Catalog

structure Entry where
  key : Nat
  history : Nat

def countSteps (n : Nat) : Nat :=
  Nat.rec 0 (fun _ a => a.succ) n

def archived (k : Nat) : Entry := ⟨k, countSteps 100000⟩
def fresh (k : Nat) : Entry := ⟨k, 0⟩

theorem sameKey (k : Nat) : (archived k).key = (fresh k).key := by
  rfl

end Catalog
