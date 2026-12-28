module
public import RindIsa.AArch64.PointSelect
public import RindIsa.AArch64Proven
@[expose] public section

namespace Rind.AArch64

def functions.PointSelect : List Proven :=
  [{ path := "rind::low::aarch64::bignum_point_select::bignum_aff_point_select_p521_neon",
     prog := PointSelect.prog, statics := [] }]

end Rind.AArch64
