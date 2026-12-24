module
public import VerifiedGarbage.TCB.Mem
@[expose] public section

/-- Consecutive bytes in the assembly model's address space. -/
def rind.memoryBytes (m : VG.Mem) (p : VG.Addr) (n : Nat) : List (BitVec 8) :=
  (List.range n).map fun i => m (p + BitVec.ofNat 64 i)
