module
public import Rind.Core.Basic
public import Rind.Der.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.der

/-- The empty assembly returns its input register unchanged. On targets
without assembly, the barrier is `black_box`, also the identity. -/
def low.ct.opaque_u64 (x : Std.U64) : Result Std.U64 := ok x

end rind.der
