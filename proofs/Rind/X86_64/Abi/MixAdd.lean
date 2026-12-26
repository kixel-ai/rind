module
public import Rind.X86_64.Generated.MixAddLinked
@[expose] public section

namespace rind.x86_64

open rind.x86_64.asm

axiom sysv_x86_64_call.mixadd {α} {c : abi.Call I α} :
    MixAddLinked c → abi.Sound c

end rind.x86_64
