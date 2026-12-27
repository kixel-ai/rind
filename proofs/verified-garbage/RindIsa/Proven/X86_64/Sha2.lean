module
public import RindIsa.X86_64.Sha2
public import RindIsa.X86_64Proven
@[expose] public section

namespace Rind.X86_64

def functions.Sha2 : List Proven :=
  [{ path := "rind::low::x86_64::sha256::sha256_block_data_order_nohw", prog := Sha2.prog .scalar256,
     ret := repRet, statics := [(Sha2.k256Name, "rind::low::x86_64::sha256::K256", Sha2.table256)] },
   { path := "rind::low::x86_64::sha256::sha256_block_data_order_ssse3", prog := Sha2.prog .ssse3,
     ret := repRet, statics := [(Sha2.k256Name, "rind::low::x86_64::sha256::K256", Sha2.table256)] },
   { path := "rind::low::x86_64::sha256::sha256_block_data_order_avx", prog := Sha2.prog .avx,
     ret := repRet, statics := [(Sha2.k256Name, "rind::low::x86_64::sha256::K256", Sha2.table256)] },
   { path := "rind::low::x86_64::sha512::sha512_block_data_order_nohw", prog := Sha2.prog .scalar512,
     ret := repRet, statics := [(Sha2.k512Name, "rind::low::x86_64::sha512::K512", Sha2.table512)] }]

end Rind.X86_64
