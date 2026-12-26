module
public import RindIsa.X86_64.Sha1
public import RindIsa.X86_64Proven
@[expose] public section

namespace Rind.X86_64

def functions.Sha1 : List Proven :=
  [{ path := "rind::low::x86_64::sha1::sha1_block_data_order_nohw", prog := Sha1.prog, ret := repRet,
     statics := [] }]

end Rind.X86_64
