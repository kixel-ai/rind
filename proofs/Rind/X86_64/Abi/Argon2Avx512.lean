module
public import Rind.X86_64.Generated.Argon2Avx512Linked
@[expose] public section

namespace rind.x86_64

open rind.x86_64.asm

axiom sysv_x86_64_call.argon2avx512 {α} {c : abi.Call I α} :
    Argon2Avx512Linked c → abi.Sound c

end rind.x86_64
