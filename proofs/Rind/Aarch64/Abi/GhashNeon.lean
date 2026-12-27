module
public import Rind.Aarch64.Generated.GhashNeonLinked
@[expose] public section

namespace rind.aarch64

axiom aapcs64_call.ghashneon {α} {c : aapcs64.Call α} :
    GhashNeonLinked c → abi.Sound c

end rind.aarch64
