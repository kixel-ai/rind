module
public import Rind.Aarch64.Generated.Sha1Linked
@[expose] public section

namespace rind.aarch64

axiom aapcs64_call.sha1 {α} {c : ArmPilot.Routine.MachineCall α} :
    Sha1Linked c → abi.Sound c

end rind.aarch64
