module
public import Rind.X86_64.Generated.CompareLinked
@[expose] public section

namespace rind.x86_64

open rind.x86_64.asm

axiom sysv_x86_64_call.compare {α} {c : abi.Call I α} :
    CompareLinked c → abi.Sound c

end rind.x86_64
