module
public import Rind.X86_64.AsmLayout
public import Rind.MontLayout
@[expose] public section

namespace rind.x86_64.mul4x
open VG rind.x86_64.asm

/-- The address of word `i` of the array at `p`. -/
abbrev wa (p : Addr) (i : Nat) : Addr := p + BitVec.ofNat 64 i * 8#64

/-- Word `i` of the array at `p`. -/
def words (M : Mem) (p : Addr) (i : Nat) : BitVec 64 := M.readW (wa p i) 64

/-- The width, `num`, which the routine reads as 32 bits. -/
def num (s : S) : Nat := (s.vg.gpr .r9).toNat

end rind.x86_64.mul4x
