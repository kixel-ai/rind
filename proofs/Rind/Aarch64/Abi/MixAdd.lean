module
public import Rind.Aarch64.Generated.MixAddLinked
@[expose] public section

namespace rind.aarch64

axiom aapcs64_call.mixadd {α} {c : aapcs64.Call α} :
    MixAddLinked c → abi.Sound c

end rind.aarch64
