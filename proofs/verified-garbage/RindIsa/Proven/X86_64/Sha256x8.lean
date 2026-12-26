module
public import RindIsa.X86_64.Sha256x8
public import RindIsa.X86_64Proven
@[expose] public section

namespace Rind.X86_64

def blocks.Sha256x8 : List (String × VG.Prog isa) :=
  [("rind::low::x86_64::sha256x8::compress", Sha256x8.prog)]

end Rind.X86_64
