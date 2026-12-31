module
public import Rind.X86_64.Generated.MontNohwLinked
@[expose] public section

namespace rind.x86_64

axiom sysv_x86_64_call.montnohw {α} [abi.Layout α] {c : kraken.Call α} :
    MontNohwLinked c → kraken.Sound c

end rind.x86_64
