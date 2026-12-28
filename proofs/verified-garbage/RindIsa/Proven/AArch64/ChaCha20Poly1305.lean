module
public import RindIsa.AArch64.ChaCha20Poly1305
public import RindIsa.AArch64Proven
@[expose] public section

namespace Rind.AArch64

def functions.ChaCha20Poly1305 : List Proven :=
  [{ path := "rind::low::aarch64::chacha20poly1305::chacha20_poly1305_seal",
     prog := ChaCha20Poly1305.sealProg,
     statics := [(ChaCha20Poly1305.constsName, "rind::low::aarch64::chacha20poly1305::CHACHA20_CONSTS",
       ChaCha20Poly1305.consts)] },
   { path := "rind::low::aarch64::chacha20poly1305::chacha20_poly1305_open",
     prog := ChaCha20Poly1305.openProg,
     statics := [(ChaCha20Poly1305.constsName, "rind::low::aarch64::chacha20poly1305::CHACHA20_CONSTS",
       ChaCha20Poly1305.consts)] }]

end Rind.AArch64
