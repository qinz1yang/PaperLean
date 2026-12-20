import Init

namespace Packet

structure Decoder (α : Type) where
  valid : Bool
  get : Nat → α

def derive (f : Nat → Bool) : Decoder Bool :=
  Nat.rec (motive := fun _ => Decoder Bool) ⟨true, f⟩ (fun _ d => d) 70000

theorem check (p q : Nat → Bool) (w : Nat) (agree : p = q) :
    (derive (fun offset => !(p (offset + 2)))).get w =
    (derive (fun offset => !(q (offset + 2)))).get w := by
  apply congrArg (fun r : Nat → Bool => (derive (fun j => !(r (j + 2)))).get w)
  exact agree

end Packet
