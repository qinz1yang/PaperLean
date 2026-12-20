import Init

namespace Heldout.Mix

universe u

structure Mixer (α : Type u) where
  unit : α
  mix : α → α → α
  neutral : ∀ x, mix unit x = x

variable {α : Type u}

class Neutral (A : Mixer α) : Prop where
  law : ∀ x, A.mix A.unit x = x

-- Both sides of the diamond return to Route. Recording the branch on
-- the trail keeps the two subgoals distinct in the synthesis table.
class Route (A : Mixer α) (depth : Nat) (trail : List Bool) : Prop where
  toNeutral : Neutral A

instance left {A : Mixer α} {n : Nat} {t : List Bool}
    [r : Route A n (true :: t)] : Route A (Nat.succ n) t := ⟨r.toNeutral⟩

instance right {A : Mixer α} {n : Nat} {t : List Bool}
    [r : Route A n (false :: t)] : Route A (Nat.succ n) t := ⟨r.toNeutral⟩

-- No route of length zero is registered. The successful instance has no
-- prerequisites, so replaying it explicitly avoids the entire search.
instance (priority := high) indirect (A : Mixer α) [r : Route A 6 []] :
    Neutral A := r.toNeutral

instance (priority := low) direct (A : Mixer α) : Neutral A := ⟨A.neutral⟩

theorem applyUnit (A : Mixer α) [h : Neutral A] (x : α) : A.mix A.unit x = x :=
  h.law x

set_option synthInstance.maxHeartbeats 216 in
theorem localMixer (x : α) : (fun _ y : α => y) x x = x := by
  let A : Mixer α := ⟨x, fun _ y => y, fun _ => rfl⟩
  exact applyUnit A x

end Heldout.Mix
