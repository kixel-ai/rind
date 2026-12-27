module
public import Rind.X86_64.Generated.RsaMontLinked
@[expose] public section

namespace rind.x86_64

axiom sysv_x86_64_call.rsamont {σ ω α Code run} {c : abi.Invocation σ ω α Code run} :
    RsaMontLinked c → abi.Sound c

end rind.x86_64
