module
public import Rind.Armv7.Types
public import Curve25519Dalek.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.armv7.curve25519

/-- The serial backend with precomputed tables, the configuration checked
against the crates.io release by `admin/prove dalek`. -/
abbrev curve25519_dalek.edwards.EdwardsPoint := Curve25519Dalek.edwards.EdwardsPoint.«32bit-tables»

end rind.armv7.curve25519
