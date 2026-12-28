module
public import RindIsa.AArch64.MlKemCompress
public import RindIsa.AArch64Proven
@[expose] public section

namespace Rind.AArch64

def functions.MlKem : List Proven :=
  [{ path := "rind::low::aarch64::mlkem::mlkem_poly_compress_d4_aarch64_asm",
     prog := MlKemCompress.d4, statics := [] },
   { path := "rind::low::aarch64::mlkem::mlkem_poly_compress_d5_aarch64_asm",
     prog := MlKemCompress.d5, statics := [] },
   { path := "rind::low::aarch64::mlkem::mlkem_poly_compress_d10_aarch64_asm",
     prog := MlKemCompress.d10, statics := [] },
   { path := "rind::low::aarch64::mlkem::mlkem_poly_compress_d11_aarch64_asm",
     prog := MlKemCompress.d11, statics := [] }]

end Rind.AArch64
