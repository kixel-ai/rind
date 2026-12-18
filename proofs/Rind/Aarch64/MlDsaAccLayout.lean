module
public import Rind.Aarch64.AsmLayout
@[expose] public section

open VG VG.AArch64 rind.aarch64.asm
namespace rind.aarch64.acc

def coeff (m : Mem) (a : Addr) (i : Nat) := (m.read (a + BitVec.ofNat 64 (4*i)) 4).toInt
def input (s : S) (r : Reg) := coeff s.vg.mem (s.vg.gpr r)

end rind.aarch64.acc
