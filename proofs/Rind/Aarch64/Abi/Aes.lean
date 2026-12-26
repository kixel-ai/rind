module
public import Rind.Aarch64.Generated.AesLinked
@[expose] public section

namespace rind.aarch64

axiom aapcs64_call.aes {α} {c : ArmPilot.Routine.SailCall α} :
    AesLinked c → abi.Sound c

end rind.aarch64
