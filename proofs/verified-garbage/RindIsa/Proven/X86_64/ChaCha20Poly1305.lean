module
public import RindIsa.X86_64.ChaCha20Poly1305
public import RindIsa.X86_64Proven
@[expose] public section

namespace Rind.X86_64

def functions.ChaCha20Poly1305 : List Proven :=
  [{ path := "rind::low::x86_64::chacha20poly1305::seal_avx2", prog := ChaCha20Poly1305.sealAvx2,
     ret := repRet,
     statics := [(ChaCha20Poly1305.constsName, "rind::low::x86_64::chacha20poly1305::CONSTS",
       ChaCha20Poly1305.consts)] },
   { path := "rind::low::x86_64::chacha20poly1305::open_avx2", prog := ChaCha20Poly1305.openAvx2,
     ret := repRet,
     statics := [(ChaCha20Poly1305.constsName, "rind::low::x86_64::chacha20poly1305::CONSTS",
       ChaCha20Poly1305.consts)] },
   { path := "rind::low::x86_64::chacha20poly1305::seal_sse", prog := ChaCha20Poly1305.sealSse,
     ret := repRet,
     statics := [(ChaCha20Poly1305.constsName, "rind::low::x86_64::chacha20poly1305::CONSTS",
       ChaCha20Poly1305.consts)] },
   { path := "rind::low::x86_64::chacha20poly1305::open_sse", prog := ChaCha20Poly1305.openSse,
     ret := repRet,
     statics := [(ChaCha20Poly1305.constsName, "rind::low::x86_64::chacha20poly1305::CONSTS",
       ChaCha20Poly1305.consts)] }]

end Rind.X86_64
