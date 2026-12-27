module
public import Rind.Aarch64.Generated.GhashPmullLinked
@[expose] public section

namespace rind.aarch64

axiom aapcs64_call.ghashpmull {α} {c : aapcs64.Call α} :
    GhashPmullLinked c → abi.Sound c

end rind.aarch64
