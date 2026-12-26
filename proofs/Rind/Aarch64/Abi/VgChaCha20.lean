module
public import Rind.Aarch64.Generated.VgChaCha20Linked
@[expose] public section

namespace rind.aarch64

axiom aapcs64_call.vgchacha20 {α} {c : ArmPilot.Routine.VgCall α} :
    VgChaCha20Linked c → abi.Sound c

end rind.aarch64
