module
public import RindIsa.AArch64.AesGcm8x192
public import RindIsa.AArch64Proven
@[expose] public section

namespace Rind.AArch64

def functions.AesGcm : List Proven :=
  [{ path := "rind::low::aarch64::aes_gcm::aesv8_gcm_8x_enc_192", prog := AesGcm8x192.encProg, statics := [] },
   { path := "rind::low::aarch64::aes_gcm::aesv8_gcm_8x_dec_192", prog := AesGcm8x192.decProg, statics := [] }]

end Rind.AArch64
