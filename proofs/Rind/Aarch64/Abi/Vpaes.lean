module
public import Rind.Aarch64.Generated.VpaesLinked
@[expose] public section

namespace rind.aarch64

axiom aapcs64_call.vpaes {α} {c : aapcs64.Call α} :
    VpaesLinked c → abi.Sound c

end rind.aarch64
