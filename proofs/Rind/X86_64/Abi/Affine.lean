module
public import Rind.X86_64.Generated.AffineLinked
@[expose] public section

namespace rind.x86_64

axiom sysv_x86_64_call.affine {σ ω α Code run} {c : abi.Invocation σ ω α Code run} :
    AffineLinked c → abi.Sound c

end rind.x86_64
