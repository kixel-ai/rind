module
public import Rind.X86_64.Generated.VgCurve25519Linked
@[expose] public section
namespace rind.x86_64
axiom sysv_x86_64_call.vgcurve25519 {α} {c : abi.Call VG.X86_64.isa α} :
    VgCurve25519Linked c → abi.Sound c
end rind.x86_64
