import Init

namespace Sheets

structure Page where
  read : Nat → Nat

def prepare (g : Nat → Nat) : Page :=
  Nat.rec (motive := fun _ => Page) ⟨g⟩ (fun _ p => p) 100000

theorem synced (f g : Nat → Nat) (i : Nat) (h : f = g) :
    (prepare (fun index => f index.succ)).read i =
    (prepare (fun index => g index.succ)).read i := by
  exact congrArg (fun u : Nat → Nat => (prepare (fun row => u row.succ)).read i) h

end Sheets
