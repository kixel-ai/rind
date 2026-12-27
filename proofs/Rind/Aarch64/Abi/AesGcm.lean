module
public import Rind.Aarch64.Generated.AesGcmLinked
@[expose] public section

namespace rind.aarch64

axiom aapcs64_call.aesgcm {α} {c : aapcs64.Call α} :
    AesGcmLinked c → abi.Sound c

end rind.aarch64
