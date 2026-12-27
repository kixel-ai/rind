module
public import RindIsa.AArch64.GhashNeon
public import RindIsa.AArch64Proven
@[expose] public section

namespace Rind.AArch64

def functions.GhashNeon : List Proven :=
  [{ path := "rind::low::aarch64::ghash_neon_armv8::gcm_init_neon", prog := GhashNeon.init, statics := [] },
   { path := "rind::low::aarch64::ghash_neon_armv8::gcm_ghash_neon", prog := GhashNeon.prog,
     statics := [(GhashNeon.masksName, "rind::low::aarch64::ghash_neon_armv8::MASKS", GhashNeon.masks)] }]

end Rind.AArch64
