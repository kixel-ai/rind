module
public import RindIsa.X86_64.Compare
public import RindIsa.X86_64Proven
@[expose] public section

namespace Rind.X86_64

def blocks.Compare : List (String × VG.Prog isa) :=
  [("rind::low::x86_64::cpu::ct_compare_16", Compare.fixed)]

end Rind.X86_64
