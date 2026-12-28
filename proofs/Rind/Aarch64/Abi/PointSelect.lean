module
public import Rind.Aarch64.Generated.PointSelectLinked
@[expose] public section

namespace rind.aarch64

axiom aapcs64_call.pointselect {α} {c : aapcs64.Call α} :
    PointSelectLinked c → abi.Sound c

end rind.aarch64
