module
public import Rind.Core.Basic
public import Rind.Der.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The functions the DER translation, `Rind.Der.Funs`, leaves opaque:
`low::ct`'s, which its secret INTEGER reader calls. -/

namespace rind.der

/-- `low::ct::into_public`, the identity, at `u64`, the one type this
translation takes it at: `der::read_secret_int` reveals a word,
which `low::ct::is_zero` computes. -/
def low.ct.into_public (v : Std.U64) : Result Std.U64 := ok v

/-- `low::ct::is_zero`: 1 if `x` is zero, else 0, its value barriers being the
identity, as `is_zero_spec` proves of each target's translation of it. -/
def low.ct.is_zero (x : Std.U64) : Result Std.U64 :=
  ok (if x.val = 0 then 1#u64 else 0#u64)

end rind.der
