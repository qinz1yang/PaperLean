import Init

namespace Sensor

structure Window where
  sample : Nat → Nat

def openWindow (instrument : Nat → Nat) : Window :=
  ⟨fun tick => Nat.succ ((Nat.rec (motive := fun _ => Window) ⟨instrument⟩
    (fun _ state => state) 82000).sample tick)⟩

def value (p : Nat → Nat) : Nat := (openWindow (fun r => p (r * 3))).sample 8

inductive Certified (x : Nat) : Prop where
  | witness : Certified x

theorem expand (p : Nat → Nat) : value p = (openWindow (fun r => p (r * 3))).sample 8 := rfl

theorem everywhere (p : Nat → Nat) (t : Nat) :
    Certified ((openWindow (fun idx => p (idx * 3))).sample t) := Certified.witness

theorem result (p : Nat → Nat) : Certified (value p) := by
  rw [expand p]
  exact everywhere p 8

end Sensor
