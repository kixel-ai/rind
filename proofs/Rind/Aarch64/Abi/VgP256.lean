module
public import Rind.Aarch64.Generated.VgP256Linked
@[expose] public section

namespace rind.aarch64

axiom aapcs64_call.vgp256 {α} {c : ArmPilot.Routine.VgCall α} :
    VgP256Linked c → abi.Sound c

end rind.aarch64
