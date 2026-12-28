module
public import Aeneas
public import Rind.Portable.DigestAlgorithm
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The rind types the portable translation leaves opaque.
`Rind.Portable.DigestDispatch` models `Ops`, and
`Rind.Portable.DigestAlgorithm` `Algorithm`. -/

namespace rind.portable

/-- The entry guard every operation holds, which changes no value and which no
model reads. -/
structure low.entry.Entry where

/-- The guard is opaque. The API theorems assume entry returns. -/
opaque low.mcdt.Mcdt : Type

/-- A hash's context functions, as `Rind.Portable.DigestDispatch` models them:
nothing, since `Hashing::start` builds the only one, of `C`'s own
`HashContext` functions, which the model calls directly. -/
@[reducible] def high.digest.Ops (_C : Type) : Type := Unit

/-- A `&'static T` that a wiped value may hold: the `T`, since only the drop
that wipes it leaves it `None`. -/
@[reducible] def low.generic.zeroise.ZeroableRef (T : Type) : Type := T

opaque mid.p256.PrivateKey : Type
opaque mid.p384.PrivateKey : Type
opaque mid.p521.PrivateKey : Type
opaque mid.p256.PublicKey : Type
opaque mid.p384.PublicKey : Type
opaque mid.p521.PublicKey : Type

end rind.portable
