module
public import Rind.Aarch64.Types
public import Rind.Aarch64.AesOps.Types
public import Rind.Vale
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.aarch64.aes

/-- The NEON AES keys aarch64 CPUs without the crypto extension run. -/
structure low.aarch64.vpaes_armv8.Key (inverse : Bool) where
  alg : rind.vale.Algorithm
  kw : List (BitVec 32)

abbrev low.aarch64.vpaes_armv8.VpaesKey := low.aarch64.vpaes_armv8.Key false
abbrev low.aarch64.vpaes_armv8.VpaesDecKey := low.aarch64.vpaes_armv8.Key true

/-- aws-lc's NEON GHASH table, which aarch64 CPUs without the crypto extension run. -/
abbrev low.aarch64.ghash_neon_armv8.NeonTable := BitVec 128

end rind.aarch64.aes
