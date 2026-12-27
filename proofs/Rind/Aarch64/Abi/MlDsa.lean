module
public import Rind.Aarch64.Generated.MlDsaLinked
@[expose] public section

namespace rind.aarch64

axiom aapcs64_call.mldsa {α} {c : aapcs64.Call α} :
    MlDsaLinked c → abi.Sound c

end rind.aarch64
