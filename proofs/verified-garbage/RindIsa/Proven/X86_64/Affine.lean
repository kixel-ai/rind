module
public import RindIsa.X86_64.Affine
public import RindIsa.X86_64Proven
@[expose] public section

namespace Rind.X86_64

def functions.Affine : List Proven :=
  [{ path := "rind::low::x86_64::ecp_nistz256::ecp_nistz256_point_add_affine",
     prog := Affine.prog false, ret := repRet, locals := Affine.locals,
     statics := [(Affine.polyName, "rind::low::x86_64::ecp_nistz256::POLY", Affine.poly)] },
   { path := "rind::low::x86_64::ecp_nistz256::ecp_nistz256_point_add_affinex",
     prog := Affine.prog true, ret := repRet, locals := Affine.locals,
     statics := [(Affine.polyName, "rind::low::x86_64::ecp_nistz256::POLY", Affine.poly)] }]

end Rind.X86_64
