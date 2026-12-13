module
public import Rind.Armv7.Funs
public import Rind.Armv7.Nist.Types
@[expose] public section
open Aeneas Aeneas.Std Result

namespace rind.armv7.nist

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

opaque high.hmac_drbg.Rfc6979.new
  {H : Type _} {Clause0_Context : Type _} {Clause0_State : Type _}
  (hashHashInst : high.hash.Hash H Clause0_Context Clause0_State) :
  Slice Std.U8 → Slice Std.U8 → Slice Std.U8 →
    Result (high.hmac_drbg.Rfc6979 H Clause0_Context Clause0_State)

opaque high.hmac_drbg.Rfc6979.Insts.RindMidRngRandomSource.fill
  {H : Type _} {Clause0_Context : Type _} {Clause0_State : Type _}
  (hashHashInst : high.hash.Hash H Clause0_Context Clause0_State) :
  high.hmac_drbg.Rfc6979 H Clause0_Context Clause0_State → Slice Std.U8 →
    Result ((core.result.Result Unit error.Error) × (high.hmac_drbg.Rfc6979 H
    Clause0_Context Clause0_State) × (Slice Std.U8))

/-- DER signature decoding, pending the same link to Rind.Der as the key decoders. -/
opaque high.ecdsa.der_to_fixed : Slice U8 → Slice U8 → Result (Bool × Slice U8)

opaque high.asn1.Error.Insts.CoreFmtDebug.fmt :
  high.asn1.Error → core.fmt.Formatter → Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter)

/-- Formatting an assertion failure. Scalar calls prove the modulus matches. -/
opaque Slice.Insts.CoreFmtDebug.fmt {T : Type} (inst : core.fmt.Debug T) :
  Slice T → core.fmt.Formatter → Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter)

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

end low.generic.limb32

/-! Other arms of the order dispatch. None is reachable for n_256. -/

namespace low.generic

opaque bignum.bignum_modadd : Slice U64 → Slice U64 → Slice U64 → Slice U64 → Result (Slice U64)

namespace limb32

opaque p384.N : Result (Std.Array U64 6#usize)
opaque p521.N : Result (Std.Array U64 9#usize)
opaque p384.bignum_montmul : Slice U64 → Slice U64 → Slice U64 → Slice U64 → Result (Slice U64)
opaque p521.bignum_montmul : Slice U64 → Slice U64 → Slice U64 → Slice U64 → Result (Slice U64)
opaque p384.bignum_demont : Slice U64 → Slice U64 → Slice U64 → Result (Slice U64)
opaque p521.bignum_demont : Slice U64 → Slice U64 → Slice U64 → Result (Slice U64)
opaque p384.bignum_modadd : Slice U64 → Slice U64 → Slice U64 → Slice U64 → Result (Slice U64)
opaque p521.bignum_modadd : Slice U64 → Slice U64 → Slice U64 → Slice U64 → Result (Slice U64)
opaque p384.bignum_modinv :
  Slice U64 → Slice U64 → Slice U64 → Slice U64 → Result (Slice U64 × Slice U64)
opaque p521.bignum_modinv :
  Slice U64 → Slice U64 → Slice U64 → Slice U64 → Result (Slice U64 × Slice U64)
opaque safegcd.bignum_modinv :
  Slice U64 → Slice U64 → Slice U64 → Slice U64 → Result (Slice U64 × Slice U64)

end limb32

end low.generic

end rind.armv7.nist
