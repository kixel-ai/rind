module
public import Rind.Aarch64.Generated.VgP384Linked
@[expose] public section

namespace rind.aarch64

axiom aapcs64_call.vgp384 {α} {c : ArmPilot.Routine.VgCall α} :
    VgP384Linked c → abi.Sound c

end rind.aarch64
