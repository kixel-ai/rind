module
public import RindIsa.AArch64.MixAdd
public import RindIsa.AArch64Proven
@[expose] public section

namespace Rind.AArch64

def blocks.MixAdd : List (String × VG.Prog isa) :=
  [("rind::low::aarch64::p256_montjmixadd::p256_montjmixadd", MixAdd.program .p256)]

end Rind.AArch64
