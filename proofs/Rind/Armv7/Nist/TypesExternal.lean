module
public import Rind.Armv7.Types
public import Rind.ReuseCache
@[expose] public section

/-! The NIST translation uses the shared agreement types from its parent. -/

namespace rind.armv7.nist

/-- The signing and verifying keys' caches use the shared, quote-checked model. -/
abbrev low.generic.reuse_cache.ReuseCache := rind.reuseCache.ReuseCache

/-- The nonce generator, whose output the signature specification leaves open. -/
opaque high.hmac_drbg.Rfc6979 (H Context State : Type) : Type

end rind.armv7.nist
