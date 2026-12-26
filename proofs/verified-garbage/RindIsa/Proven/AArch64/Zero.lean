module
public import RindIsa.AArch64.Zero
public import RindIsa.AArch64Proven
@[expose] public section

namespace Rind.AArch64

def functions.Zero : List Proven :=
  [{ path := "rind::low::aarch64::cpu::zero_bytes", prog := Zero.prog, statics := [] }]

end Rind.AArch64
