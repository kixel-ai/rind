module
public import Rind.Aarch64.Generated.VgChaCha20Poly1305Linked
@[expose] public section

namespace rind.aarch64

axiom aapcs64_call.vgchacha20poly1305 {α} {c : ArmPilot.Routine.VgCall α} :
    VgChaCha20Poly1305Linked c → abi.Sound c

end rind.aarch64
