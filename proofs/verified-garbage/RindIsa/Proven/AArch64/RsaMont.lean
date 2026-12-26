module
public import RindIsa.AArch64.BnMulMont
public import RindIsa.AArch64Proven
@[expose] public section

namespace Rind.AArch64

namespace BnMulMont

def path := "rind::low::aarch64::mont::bn_mul_mont"

/-- The same blocks and branch tests for inventory and hardware comparison. -/
def pieces : List (String × VG.Prog isa) :=
  order.map fun l =>
    let (is, exit) := piece l
    (path, match exit with
      | .branch c .. => .seq (.block is) (.ite c (.block []) (.block []))
      | _ => .block is)

end BnMulMont

end Rind.AArch64
