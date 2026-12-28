module
public import Rind.X86_64.Generated.Sha512Linked
@[expose] public section

namespace rind.x86_64

axiom sysv_x86_64_call.sha512 {α} [abi.Layout α] {c : kraken.Call α} :
    Sha512Linked c → kraken.Sound c

end rind.x86_64
