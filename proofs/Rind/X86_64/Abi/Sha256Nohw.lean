module
public import Rind.X86_64.Generated.Sha256NohwLinked
@[expose] public section

namespace rind.x86_64

axiom sysv_x86_64_call.sha256nohw {α} [abi.Layout α] {c : kraken.Call α} :
    Sha256NohwLinked c → kraken.Sound c

end rind.x86_64
