module
public import Rind.X86_64.Generated.AffineLinked
@[expose] public section

namespace rind.x86_64

open rind.x86_64.asm

axiom sysv_x86_64_call.affine {α} {c : abi.Call I α} :
    AffineLinked c → abi.Sound c

end rind.x86_64
