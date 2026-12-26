module
public import Rind.X86_64.Generated.MlDsaLinked
@[expose] public section

namespace rind.x86_64

open rind.x86_64.asm

axiom sysv_x86_64_call.mldsa {α} {c : abi.Call I α} :
    MlDsaLinked c → abi.Sound c

end rind.x86_64
