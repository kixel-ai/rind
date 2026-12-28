module
public import RindIsa.AArch64.AesGcmShort
public import RindIsa.AArch64Proven
@[expose] public section

namespace Rind.AArch64

def functions.AesGcmShort : List Proven :=
  [{ path := "rind::low::aarch64::aes_gcm_short::aes128_gcm_short_seal", prog := AesGcmShort.prog false 10, statics := [] },
   { path := "rind::low::aarch64::aes_gcm_short::aes128_gcm_short_open", prog := AesGcmShort.prog true 10, statics := [] },
   { path := "rind::low::aarch64::aes_gcm_short::aes192_gcm_short_seal", prog := AesGcmShort.prog false 12, statics := [] },
   { path := "rind::low::aarch64::aes_gcm_short::aes192_gcm_short_open", prog := AesGcmShort.prog true 12, statics := [] },
   { path := "rind::low::aarch64::aes_gcm_short::aes256_gcm_short_seal", prog := AesGcmShort.prog false 14, statics := [] },
   { path := "rind::low::aarch64::aes_gcm_short::aes256_gcm_short_open", prog := AesGcmShort.prog true 14, statics := [] }]

end Rind.AArch64
