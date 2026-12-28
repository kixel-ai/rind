module
public import RindIsa.X86_64.GhashSsse3
public import RindIsa.X86_64Proven
@[expose] public section

namespace Rind.X86_64

def functions.Ghash : List Proven :=
  [{ path := "rind::low::x86_64::ghash_ssse3_x86_64::gcm_ghash_ssse3", prog := GhashSsse3.prog, ret := repRet,
     statics := [(GhashSsse3.reverseName, "rind::low::x86_64::ghash_ssse3_x86_64::REVERSE_BYTES", GhashSsse3.reverseBytes),
       (GhashSsse3.maskName, "rind::low::x86_64::ghash_ssse3_x86_64::LOW4_MASK", GhashSsse3.low4Mask)] }]

end Rind.X86_64
