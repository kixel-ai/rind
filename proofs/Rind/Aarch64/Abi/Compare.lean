module
public import Rind.Aarch64.Generated.CompareLinked
@[expose] public section

namespace rind.aarch64

axiom aapcs64_call.compare {α} {c : ArmPilot.Routine.SailBlockCall α} :
    CompareLinked c → abi.Sound c

end rind.aarch64
