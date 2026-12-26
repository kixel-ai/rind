module
public import Rind.Aarch64.Generated.VgRsaLinked
@[expose] public section

namespace rind.aarch64

axiom aapcs64_call.vgrsa {α} {c : ArmPilot.Routine.VgCall α} :
    VgRsaLinked c → abi.Sound c

end rind.aarch64
