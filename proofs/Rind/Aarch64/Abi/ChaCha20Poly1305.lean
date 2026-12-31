module
public import Rind.Aarch64.Generated.ChaCha20Poly1305Linked
@[expose] public section

namespace rind.aarch64

axiom aapcs64_call.chacha20poly1305 {α} {c : aapcs64.Call α} :
    ChaCha20Poly1305Linked c → abi.Sound c

end rind.aarch64
