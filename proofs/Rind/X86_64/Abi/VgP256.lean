module
public import Rind.X86_64.Generated.VgP256Linked
@[expose] public section
namespace rind.x86_64
axiom sysv_x86_64_call.vgp256 {α} {c : abi.Call VG.X86_64.isa α} :
    VgP256Linked c → abi.Sound c
end rind.x86_64
