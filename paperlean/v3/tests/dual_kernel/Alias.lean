import Init

namespace Sequence

structure Segment where
  fetch : Nat → Nat

def tabulate (stream : Nat → Nat) : Segment :=
  ⟨fun atIndex => Nat.succ ((Nat.rec (motive := fun _ => Segment) ⟨stream⟩
    (fun _ old => old) 85000).fetch atIndex)⟩

def hop (f : Nat → Nat) (k : Nat) := (tabulate (fun n => f (2 * n))).fetch k

theorem ext (p q : Nat → Nat) (k : Nat) (h : p = q) : hop p k = hop q k := by
  unfold hop
  exact congrArg (fun s : Nat → Nat => (tabulate (fun position => s (2 * position))).fetch k) h

end Sequence
