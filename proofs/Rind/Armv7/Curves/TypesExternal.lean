module
public import Rind.Armv7.Curve25519.Types
public import Rind.Armv7.Nist.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.armv7.curves

/-- The X448 ladder lies outside the translated agreement proofs. -/
opaque mid.x448.PrivateKey : Type
opaque mid.x448.PublicKey : Type
opaque high.agreement.X448Curve : Type

/-- A curve's key agreement functions, as `Rind.Armv7.Dispatch` models them:
nothing, since `Keyed::private_key` builds each `Ops<K::Key>` from the curve
marker `K`'s own `Agree` functions, which the model calls directly. -/
@[reducible] def high.agreement.Ops (_Key : Type) : Type := Unit

end rind.armv7.curves
