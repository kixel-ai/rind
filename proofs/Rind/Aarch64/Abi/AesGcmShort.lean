module
public import Rind.Aarch64.Generated.AesGcmShortLinked
@[expose] public section

namespace rind.aarch64

axiom aapcs64_call.aesgcmshort {α} {c : aapcs64.Call α} :
    AesGcmShortLinked c → abi.Sound c

end rind.aarch64
