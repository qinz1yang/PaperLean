import Init

namespace Quota

def lengthOf (n : Nat) : Nat := Nat.rec 1 (fun _ a => a.succ) n

def admissible (x : Fin (lengthOf 60000)) : Nat := x.val

end Quota
