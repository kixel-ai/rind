module
public import Rind.Aarch64.Generated.VgPbkdf2Linked
@[expose] public section

namespace rind.aarch64

axiom aapcs64_call.vgpbkdf2 {α} {c : ArmPilot.Routine.VgCall α} :
    VgPbkdf2Linked c → abi.Sound c

end rind.aarch64
