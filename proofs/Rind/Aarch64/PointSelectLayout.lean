module
public import Rind.Aarch64.AsmLayout
public import RindIsa.AArch64.PointSelect
@[expose] public section

open VG rind.aarch64.asm
namespace rind.aarch64.pointSelect

/-- The 16 rows of 144 bytes the routine reads, and the 144 it writes. -/
def table (s : S) : Region := ⟨s.vg.gpr .x1, 2304⟩
def out (s : S) : Region := ⟨s.vg.gpr .x0, 144⟩

structure Pre (s : S) : Prop where
  rd : s.vg.rd = [table s]
  wr : s.vg.wr = [out s]

end rind.aarch64.pointSelect
