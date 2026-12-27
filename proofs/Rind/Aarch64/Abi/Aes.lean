module
public import Rind.Aarch64.Generated.AesLinked
@[expose] public section

namespace rind.aarch64

axiom aapcs64_call.aes {α} {c : aapcs64.Call α} :
    AesLinked c → abi.Sound c

end rind.aarch64
