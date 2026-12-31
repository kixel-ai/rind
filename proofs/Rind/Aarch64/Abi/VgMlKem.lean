module
public import Rind.Aarch64.Generated.VgMlKemLinked
@[expose] public section

namespace rind.aarch64

axiom aapcs64_call.vgmlkem {α} {c : aapcs64.Call α} :
    VgMlKemLinked c → abi.Sound c

end rind.aarch64
