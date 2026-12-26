module
public import Rind.Aarch64.Generated.Sha256Linked
@[expose] public section

namespace rind.aarch64

axiom aapcs64_call.sha256 {α} {c : ArmPilot.Routine.SailCall α} :
    Sha256Linked c → abi.Sound c

end rind.aarch64
