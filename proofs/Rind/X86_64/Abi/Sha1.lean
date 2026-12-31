module
public import Rind.X86_64.Generated.Sha1Linked
@[expose] public section

namespace rind.x86_64

axiom sysv_x86_64_call.sha1 {α} [abi.Layout α] {c : kraken.Call α} :
    Sha1Linked c → kraken.Sound c

end rind.x86_64
