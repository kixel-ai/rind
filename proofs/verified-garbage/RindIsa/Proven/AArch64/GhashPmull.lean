module
public import RindIsa.AArch64.GhashPmull
public import RindIsa.AArch64Proven
@[expose] public section

namespace Rind.AArch64

def functions.GhashPmull : List Proven :=
  [{ path := "rind::low::aarch64::ghash_pmull::gcm_init_pmull", prog := GhashPmull.init, statics := [] },
   { path := "rind::low::aarch64::ghash_pmull::gcm_ghash_pmull", prog := GhashPmull.prog, statics := [] }]

end Rind.AArch64
