module
public import Rind.X86_64.Generated.Sha256x8Linked
@[expose] public section

namespace rind.x86_64

open rind.x86_64.asm

axiom sysv_x86_64_call.sha256x8 {α} {c : abi.Call I α} :
    Sha256x8Linked c → abi.Sound c

end rind.x86_64
