module
public import RindIsa.X86_64.CopyRow
public import RindIsa.X86_64Proven
@[expose] public section

namespace Rind.X86_64

def functions.CopyRow : List Proven :=
  [{ path := "rind::low::x86_64::bignum_copy_row_from_table_avx2::copy_row_avx2",
     prog := CopyRow.prog, ret := plainRet, statics := [] }]

end Rind.X86_64
