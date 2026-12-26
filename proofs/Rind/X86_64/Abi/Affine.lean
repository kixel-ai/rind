module
public import Rind.X86_64.Generated.AffineLinked
@[expose] public section

namespace rind.x86_64

axiom sysv_x86_64_call.affine {isa α Code run} {c : abi.Invocation isa α Code run} :
    AffineLinked c → abi.Sound c

end rind.x86_64
