module
public import Rind.X86_64.Generated.Sha256Linked
@[expose] public section

namespace rind.x86_64

open rind.x86_64.asm

axiom sysv_x86_64_call.sha256 {α} {c : abi.Call I α} :
    Sha256Linked c → abi.Sound c

end rind.x86_64
