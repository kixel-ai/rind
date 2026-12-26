module
public import Rind.X86_64.Generated.VgChaCha20Poly1305Linked
@[expose] public section

namespace rind.x86_64

axiom sysv_x86_64_call.vgchacha20poly1305 {α} {c : abi.Call VG.X86_64.isa α} :
    VgChaCha20Poly1305Linked c → abi.Sound c

end rind.x86_64
