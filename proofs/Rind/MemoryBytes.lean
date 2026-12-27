module
@[expose] public section

/-- Consecutive bytes of memory. -/
def rind.memoryBytes (m : BitVec 64 → BitVec 8) (p : BitVec 64) (n : Nat) : List (BitVec 8) :=
  (List.range n).map fun i => m (p + BitVec.ofNat 64 i)
