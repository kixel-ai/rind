module
public import Rind.Aarch64.Generated.VgSha512Linked
@[expose] public section

namespace rind.aarch64

axiom aapcs64_call.vgsha512 {α} {c : ArmPilot.Routine.VgCall α} :
    VgSha512Linked c → abi.Sound c

end rind.aarch64
