module
public import Rind.Aarch64.Nist.Funs
public import Rind.P256Table
@[expose] public section
open rind.spec rind.aarch64.nist

namespace rind.aarch64

/-- The translated generator table holds every multiple read by the six-bit comb. -/
theorem tabulated : p256Tabulates p256G low.p256.precomp.CURVE_GENERATOR_PRECOMP :=
  p256Table.tabulates_of_ok (by decide +kernel)

end rind.aarch64
