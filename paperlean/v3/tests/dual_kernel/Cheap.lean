import Init

namespace Cursor

structure Table where
  read : Nat → Nat

def pack (f : Nat → Nat) : Table := ⟨f⟩

theorem same (p q : Nat → Nat) (i : Nat) (h : p = q) :
    (pack (fun index => p index.succ)).read i =
    (pack (fun index => q index.succ)).read i := by
  exact congrArg (fun u : Nat → Nat => (pack (fun row => u row.succ)).read i) h

end Cursor
