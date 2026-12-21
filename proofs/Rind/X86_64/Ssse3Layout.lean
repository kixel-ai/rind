module
public import RindIsa.X86_64
@[expose] public section

namespace Rind.X86_64.Ssse3
open VG

/-- The two obligations of MOVDQA, including the value at the address. -/
def ReadRow (s : State) (a : Addr) (v : BitVec 128) : Prop :=
  a.toNat % 16 = 0 ∧ s.vg.load128 a = some v

end Rind.X86_64.Ssse3
