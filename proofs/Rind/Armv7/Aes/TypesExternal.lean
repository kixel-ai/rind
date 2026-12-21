module
public import Rind.Armv7.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.armv7.aes

/-- The crypto extension's GHASH table. -/
opaque low.arm.ghashv8_armx.GhashTable : Type

/-- NEON's GHASH table. -/
opaque low.arm.ghash_armv4.NeonTable : Type

end rind.armv7.aes
