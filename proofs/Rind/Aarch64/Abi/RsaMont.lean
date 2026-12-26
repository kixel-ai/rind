module
public import Rind.Aarch64.Generated.RsaMontLinked
@[expose] public section

namespace rind.aarch64

axiom aapcs64_call.rsamont {α} {c : ArmPilot.Routine.MachineCall α} :
    RsaMontLinked c → abi.Sound c

end rind.aarch64
