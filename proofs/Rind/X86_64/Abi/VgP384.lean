module
public import Rind.X86_64.Generated.VgP384Linked
@[expose] public section
namespace rind.x86_64
axiom sysv_x86_64_call.vgp384 {α} {c : abi.Call VG.X86_64.isa α} :
    VgP384Linked c → abi.Sound c
end rind.x86_64
