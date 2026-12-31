module
public import Rind.X86_64.Generated.ChaCha20Linked
@[expose] public section

namespace rind.x86_64

open rind.x86_64.asm

axiom sysv_x86_64_call.chacha20 {α} {c : abi.Invocation S (List VG.Leak) α (Option Rind.X86_64.ChaCha20Ssse3.Label)
    Rind.X86_64.ChaCha20Ssse3.Run} :
    ChaCha20Linked c → abi.Sound c

end rind.x86_64
