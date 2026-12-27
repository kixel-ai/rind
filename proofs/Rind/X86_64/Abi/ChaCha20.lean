module
public import Rind.X86_64.Generated.ChaCha20Linked
@[expose] public section

namespace rind.x86_64

axiom sysv_x86_64_call.chacha20 {σ ω α Code run} {c : abi.Invocation σ ω α Code run} :
    ChaCha20Linked c → abi.Sound c

end rind.x86_64
