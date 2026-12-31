module
public import Rind.X86_64.Generated.VgMlKemLinked
@[expose] public section
namespace rind.x86_64
axiom sysv_x86_64_call.vgmlkem {α} {c : abi.Call VG.X86_64.isa α} :
    VgMlKemLinked c → abi.Sound c
end rind.x86_64
