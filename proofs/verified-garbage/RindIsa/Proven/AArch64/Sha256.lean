module
public import RindIsa.AArch64.Sha256Hw
public import RindIsa.AArch64.Sha256Scalar
public import RindIsa.AArch64.Sha256x4
public import RindIsa.AArch64Proven
@[expose] public section

namespace Rind.AArch64

def functions.Sha256 : List Proven :=
  [{ path := "rind::low::aarch64::sha256::sha256_block_data_order_nohw", prog := Sha256Scalar.prog,
     statics := [(Sha256Hw.kName, "rind::low::aarch64::sha256::K256", Sha256Scalar.table)] },
   { path := "rind::low::aarch64::sha256::sha256_block_data_order_hw", prog := Sha256Hw.prog,
     statics := [(Sha256Hw.kName, "rind::low::aarch64::sha256::K256", Sha256Hw.table)] },
   { path := "rind::low::aarch64::sha256x8::sha256_compress_x4", prog := Sha256x4.prog,
     statics := [(Sha256x4.kName, "rind::low::aarch64::sha256::K256", Sha256x4.table)] }]

end Rind.AArch64
