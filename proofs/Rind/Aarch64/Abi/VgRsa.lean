module
public import Rind.Aarch64.Generated.VgRsaLinked
@[expose] public section

namespace rind.aarch64

axiom aapcs64_call.vgrsa {α} {c : aapcs64.Call α} :
    VgRsaLinked c → abi.Sound c

end rind.aarch64
