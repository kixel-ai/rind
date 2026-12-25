import Armv9.Base

/-! `asl_Int` as Sail prints it, without `result`'s type. Lean takes that type from the
first branch, a `Nat`; the upstream library then turned the signed branch's negative numbers into 0.
On `Sail.lean` it does not compile. -/

namespace Trial.Refused
open Armv9 Sail

/--
error: Application type mismatch: The argument
  x.toInt
has type
  Int
but is expected to have type
  Nat
in the application
  pure x.toInt
-/
#guard_msgs in
def asl_Int {k_N : Nat} [Hooks] (x : (BitVec k_N)) (is_unsigned : Bool) : SailM Int := do
  let result ← do
    if (is_unsigned : Bool)
    then (pure (BitVec.toNat x))
    else
      (do
        sail_assert ((Sail.BitVec.length x) >b 0) "src/builtins.sail:134.33-134.34"
        (pure (BitVec.toInt x)))
  (pure result)

end Trial.Refused
