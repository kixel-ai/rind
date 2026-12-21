module
public import Rind.Armv7.Funs
public import Rind.Armv7.Nist.Types
@[expose] public section
open Aeneas Aeneas.Std Result

namespace rind.armv7.nist

opaque mid.p256.PrivateKey.new_random : Result (core.result.Result mid.p256.PrivateKey error.Error)

opaque mid.p384.PrivateKey.new_random : Result (core.result.Result mid.p384.PrivateKey error.Error)

opaque mid.p521.PrivateKey.new_random : Result (core.result.Result mid.p521.PrivateKey error.Error)

-- Reuse the cache model for ECDSA's odd multiples and encoded public key.
abbrev low.generic.reuse_cache.ReuseCache.new {T : Type}
    (coredefaultDefaultInst : core.default.Default T) :=
  rind.reuseCache.new coredefaultDefaultInst

abbrev low.generic.reuse_cache.ReuseCache.get_or_build_now {T T1 : Type}
    (_coremarkerCopyInst : core.marker.Copy T) (_coredefaultDefaultInst : core.default.Default T)
    (coreopsfunctionFnOnceT1TupleTInst : core.ops.function.FnOnce T1 Unit T) :=
  rind.reuseCache.get_or_build_now coreopsfunctionFnOnceT1TupleTInst

abbrev low.generic.reuse_cache.ReuseCache.get_or_build {T T1 : Type}
    (_coredefaultDefaultInst : core.default.Default T)
    (coreopsfunctionFnOnceT1TupleTInst : core.ops.function.FnOnce T1 Unit T) :=
  rind.reuseCache.get_or_build coreopsfunctionFnOnceT1TupleTInst

abbrev low.generic.reuse_cache.ReuseCache.Insts.CoreCloneClone.clone {T : Type}
    (_coremarkerCopyInst : core.marker.Copy T) (coredefaultDefaultInst : core.default.Default T) :=
  rind.reuseCache.clone coredefaultDefaultInst

/-- P-256's ECDSA key generation takes a `dyn RandomSource` in Rust. -/
opaque high.curve.P256.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.generate_random_key
  {T0 : Type _} (midrngRandomSourceInst : mid.rng.RandomSource T0) :
  T0 → Result ((core.result.Result mid.p256.StaticPrivateKey error.Error) × T0)

/-- P-384's ECDSA key generation takes a `dyn RandomSource` in Rust. -/
opaque high.curve.P384.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.generate_random_key
  {T0 : Type _} (midrngRandomSourceInst : mid.rng.RandomSource T0) :
  T0 → Result ((core.result.Result mid.p384.StaticPrivateKey error.Error) × T0)

/-- P-521's ECDSA key generation takes a `dyn RandomSource` in Rust. -/
opaque high.curve.P521.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.generate_random_key
  {T0 : Type _} (midrngRandomSourceInst : mid.rng.RandomSource T0) :
  T0 → Result ((core.result.Result mid.p521.StaticPrivateKey error.Error) × T0)

opaque high.asn1.Error.Insts.CoreFmtDebug.fmt :
  high.asn1.Error → core.fmt.Formatter → Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter)

/-- The empty register barrier returns its input unchanged. -/
def low.ct.opaque_u32 (x : U32) : Result U32 := ok x

namespace low.generic.limb32

/-- Eight little-endian 32-bit limbs in the generated P-256 APIs. -/
abbrev Limbs := Std.Array U32 8#usize

/- The derived trait instances are emitted for these Copy types. No P-256
operation calls either clone method. -/
opaque fiat_p256.fiat_p256_montgomery_domain_field_element.Insts.CoreCloneClone.clone :
  Limbs → Result Limbs
opaque fiat_p256_scalar.fiat_p256_scalar_montgomery_domain_field_element.Insts.CoreCloneClone.clone :
  Limbs → Result Limbs

opaque fiat_p256.fiat_p256_add : Limbs → Limbs → Limbs → Result Limbs
opaque fiat_p256.fiat_p256_sub : Limbs → Limbs → Limbs → Result Limbs
opaque fiat_p256.fiat_p256_opp : Limbs → Limbs → Result Limbs
opaque fiat_p256.fiat_p256_to_montgomery : Limbs → Limbs → Result Limbs
opaque fiat_p256.fiat_p256_from_montgomery : Limbs → Limbs → Result Limbs
opaque fiat_p256.fiat_p256_nonzero : U32 → Limbs → Result U32
opaque fiat_p256.fiat_p256_selectznz : Limbs → U8 → Limbs → Limbs → Result Limbs
opaque fiat_p256.fiat_p256_set_one : Limbs → Result Limbs
opaque fiat_p256_scalar.fiat_p256_scalar_add : Limbs → Limbs → Limbs → Result Limbs
opaque fiat_p256_scalar.fiat_p256_scalar_to_montgomery : Limbs → Limbs → Result Limbs
opaque fiat_p256_scalar.fiat_p256_scalar_from_montgomery : Limbs → Limbs → Result Limbs

/-- Twelve little-endian 32-bit limbs in the generated P-384 APIs. -/
abbrev Limbs384 := Std.Array U32 12#usize

/- The derived trait instances are emitted for these Copy types. No P-384
operation calls either clone method. -/
opaque fiat_p384.fiat_p384_montgomery_domain_field_element.Insts.CoreCloneClone.clone :
  Limbs384 → Result Limbs384
opaque fiat_p384_scalar.fiat_p384_scalar_montgomery_domain_field_element.Insts.CoreCloneClone.clone :
  Limbs384 → Result Limbs384

opaque fiat_p384.fiat_p384_add : Limbs384 → Limbs384 → Limbs384 → Result Limbs384
opaque fiat_p384.fiat_p384_sub : Limbs384 → Limbs384 → Limbs384 → Result Limbs384
opaque fiat_p384.fiat_p384_opp : Limbs384 → Limbs384 → Result Limbs384
opaque fiat_p384.fiat_p384_to_montgomery : Limbs384 → Limbs384 → Result Limbs384
opaque fiat_p384.fiat_p384_from_montgomery : Limbs384 → Limbs384 → Result Limbs384
opaque fiat_p384.fiat_p384_nonzero : U32 → Limbs384 → Result U32
opaque fiat_p384.fiat_p384_selectznz : Limbs384 → U8 → Limbs384 → Limbs384 → Result Limbs384
opaque fiat_p384.fiat_p384_set_one : Limbs384 → Result Limbs384
opaque fiat_p384_scalar.fiat_p384_scalar_add : Limbs384 → Limbs384 → Limbs384 → Result Limbs384
opaque fiat_p384_scalar.fiat_p384_scalar_to_montgomery : Limbs384 → Limbs384 → Result Limbs384
opaque fiat_p384_scalar.fiat_p384_scalar_from_montgomery : Limbs384 → Limbs384 → Result Limbs384

opaque fiat_p384_scalar.fiat_p384_scalar_set_one : Limbs384 → Result Limbs384

/-- Nineteen unsaturated limbs, shared by the loose and tight P-521 types. -/
abbrev Fe521 := Std.Array U32 19#usize

namespace fiat_p521

-- The generated Copy instances mention Clone. Arithmetic never calls it.
opaque fiat_p521_tight_field_element.Insts.CoreCloneClone.clone : Fe521 → Result Fe521
opaque fiat_p521_loose_field_element.Insts.CoreCloneClone.clone : Fe521 → Result Fe521

opaque fiat_p521_carry_mul : Fe521 → Fe521 → Fe521 → Result Fe521
opaque fiat_p521_carry_square : Fe521 → Fe521 → Result Fe521
opaque fiat_p521_carry : Fe521 → Fe521 → Result Fe521
opaque fiat_p521_add : Fe521 → Fe521 → Fe521 → Result Fe521
opaque fiat_p521_sub : Fe521 → Fe521 → Fe521 → Result Fe521
opaque fiat_p521_opp : Fe521 → Fe521 → Result Fe521
opaque fiat_p521_relax : Fe521 → Fe521 → Result Fe521
opaque fiat_p521_selectznz : Fe521 → U8 → Fe521 → Fe521 → Result Fe521

end fiat_p521

end low.generic.limb32

/-! The generic fallback for moduli other than the NIST group orders. -/

namespace low.generic

opaque bignum.bignum_modadd : Slice U64 → Slice U64 → Slice U64 → Slice U64 → Result (Slice U64)

namespace limb32

opaque safegcd.bignum_modinv :
  Slice U64 → Slice U64 → Slice U64 → Slice U64 → Result (Slice U64 × Slice U64)

end limb32

end low.generic

end rind.armv7.nist
