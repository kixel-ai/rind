module
public import Rind.Armv7.Nist.Funs
public import Rind.P256Table
@[expose] public section
open rind.spec rind.armv7.nist

namespace rind.armv7

/-- The translated generator table holds every multiple read by the six-bit comb. -/
theorem tabulated : p256Tabulates p256G low.p256.precomp.CURVE_GENERATOR_PRECOMP :=
  p256Table.tabulates_of_ok (by decide +kernel)

end rind.armv7
