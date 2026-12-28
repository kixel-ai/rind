module
public import RindIsa.X86_64.MixAdd
public import RindIsa.X86_64Proven
@[expose] public section

namespace Rind.X86_64

def blocks.MixAdd : List (String × VG.Prog isa) :=
  [("rind::low::x86_64::p256_montjmixadd::p256_montjmixadd", MixAdd.block256 MixAdd.p256),
   ("rind::low::x86_64::p256_montjmixadd_alt::p256_montjmixadd_alt", MixAdd.block256 MixAdd.p256Alt),
   ("rind::low::x86_64::p384_montjmixadd::p384_montjmixadd", MixAdd.block384 MixAdd.p384),
   ("rind::low::x86_64::p384_montjmixadd_alt::p384_montjmixadd_alt", MixAdd.block384 MixAdd.p384Alt)]

end Rind.X86_64
