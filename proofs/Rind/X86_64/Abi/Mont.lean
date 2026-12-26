module
public import Rind.X86_64.Generated.MontLinked
@[expose] public section

namespace rind.x86_64

open rind.x86_64.asm

axiom sysv_x86_64_call.mont {α} {c : abi.Call I α} :
    MontLinked c → abi.Sound c

end rind.x86_64
