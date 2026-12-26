module
public import Rind.X86_64.Generated.VgChaCha20Linked
@[expose] public section

namespace rind.x86_64

axiom sysv_x86_64_call.vgchacha20 {α} {c : abi.Call VG.X86_64.isa α} :
    VgChaCha20Linked c → abi.Sound c

end rind.x86_64
