module
public import RindIsa.X86_64.Zero
public import RindIsa.X86_64Proven
@[expose] public section

namespace Rind.X86_64

def functions.Zero : List Proven :=
  [{ path := "rind::low::x86_64::cpu::zero_bytes_avx2", prog := Zero.prog true, ret := plainRet, statics := [] },
   { path := "rind::low::x86_64::cpu::zero_bytes_sse2", prog := Zero.prog false, ret := plainRet, statics := [] }]

end Rind.X86_64
