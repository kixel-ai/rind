module
public import Rind.Aarch64.Generated.Argon2Linked
@[expose] public section

namespace rind.aarch64

axiom aapcs64_call.argon2 {α} {c : ArmPilot.Routine.SailCall α} :
    Argon2Linked c → abi.Sound c

end rind.aarch64
