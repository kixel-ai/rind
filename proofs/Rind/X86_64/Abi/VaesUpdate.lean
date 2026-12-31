module
public import Rind.X86_64.Generated.VaesUpdateLinked
@[expose] public section

namespace rind.x86_64

open rind.x86_64.asm

axiom sysv_x86_64_call.vaesupdate {α} {c : abi.Call I α} :
    VaesUpdateLinked c → abi.Sound c

end rind.x86_64
