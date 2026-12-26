module
public import Rind.X86_64.Generated.GhashLinked
@[expose] public section

namespace rind.x86_64

open rind.x86_64.asm

axiom sysv_x86_64_call.ghash {α} {c : abi.Call I α} :
    GhashLinked c → abi.Sound c

end rind.x86_64
