module
public import RindIsa.AArch64.Compare
public import RindIsa.AArch64Proven
@[expose] public section

namespace Rind.AArch64

def blocks.Compare : List (String × VG.Prog isa) :=
  [("rind::low::aarch64::cpu::ct_compare_16", Compare.fixed)]

end Rind.AArch64
