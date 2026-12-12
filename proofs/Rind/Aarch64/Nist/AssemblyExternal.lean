module
public import Rind.Aarch64.Funs
public import Rind.Aarch64.Nist.Types
public import Rind.Aarch64.PointSelectModel
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The rind functions the aarch64 NIST curve and ECDSA translation
(`Rind.Aarch64.Nist.Funs`) leaves opaque. -/

namespace rind.aarch64.nist
open rind.aarch64

/-! Table selects, from `Rind.Aarch64.PointSelectModel`. -/

abbrev low.aarch64.bignum_point_select.bignum_aff_point_select_p384 :=
  rind.aarch64.low.aarch64.bignum_point_select.bignum_aff_point_select_p384

abbrev low.aarch64.bignum_point_select.bignum_aff_point_select_p521 :=
  rind.aarch64.low.aarch64.bignum_point_select.bignum_aff_point_select_p521

/-! P-521's s2n-bignum routines. -/

opaque low.aarch64.bignum_add_p521.bignum_add_p521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.aarch64.bignum_inv_p521.bignum_inv_p521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.aarch64.bignum_neg_p521.bignum_neg_p521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.aarch64.bignum_mod_n521.bignum_mod_n521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.aarch64.bignum_mul_p521.bignum_mul_p521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.aarch64.bignum_sqr_p521.bignum_sqr_p521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.aarch64.p521_jadd.p521_jadd :
  Array Std.U64 27#usize → Array Std.U64 27#usize → Array Std.U64 27#usize → Result (Array Std.U64 27#usize)

opaque low.aarch64.p521_jdouble.p521_jdouble :
  Array Std.U64 27#usize → Array Std.U64 27#usize → Result (Array Std.U64 27#usize)

opaque low.aarch64.p521_jscalarmul.p521_jscalarmul :
  Array Std.U64 27#usize → Array Std.U64 9#usize → Array Std.U64 27#usize → Result (Array Std.U64 27#usize)

opaque low.aarch64.p521_jmixadd.p521_jmixadd :
  Array Std.U64 27#usize → Array Std.U64 27#usize → Array Std.U64 18#usize → Result (Array Std.U64 27#usize)

/-! P-256's s2n-bignum routines. -/

opaque low.aarch64.bignum_tomont_p256.bignum_tomont_p256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.aarch64.bignum_demont_p256.bignum_demont_p256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.aarch64.bignum_add_p256.bignum_add_p256
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

opaque low.aarch64.bignum_montmul_p256.bignum_montmul_p256
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

opaque low.aarch64.bignum_montsqr_p256.bignum_montsqr_p256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.aarch64.bignum_mod_n256.bignum_mod_n256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.aarch64.p256_scalarmul.p256_scalarmul
  :
  Array Std.U64 8#usize → Array Std.U64 4#usize → Array Std.U64 8#usize →
    Result (Array Std.U64 8#usize)

opaque low.aarch64.p256_scalarmulbase.p256_scalarmulbase
  :
  Array Std.U64 8#usize → Array Std.U64 4#usize → Array (Array Std.U64
    256#usize) 43#usize → Result (Array Std.U64 8#usize)

opaque low.aarch64.bignum_inv_p256.bignum_inv_p256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.aarch64.bignum_neg_p256.bignum_neg_p256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.aarch64.p256_montjadd.p256_montjadd
  :
  Array Std.U64 12#usize → Array Std.U64 12#usize → Array Std.U64 12#usize
    → Result (Array Std.U64 12#usize)

opaque low.aarch64.p256_montjdouble.p256_montjdouble
  : Array Std.U64 12#usize → Array Std.U64 12#usize → Result (Array Std.U64 12#usize)

opaque low.aarch64.p256_montjmixadd.p256_montjmixadd
  :
  Array Std.U64 12#usize → Array Std.U64 12#usize → Array Std.U64 8#usize
    → Result (Array Std.U64 12#usize)

/-! P-384's s2n-bignum routines. -/

opaque low.aarch64.bignum_add_p384.bignum_add_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Array Std.U64 6#usize →
    Result (Array Std.U64 6#usize)

opaque low.aarch64.bignum_demont_p384.bignum_demont_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.aarch64.bignum_inv_p384.bignum_inv_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.aarch64.bignum_montmul_p384.bignum_montmul_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Array Std.U64 6#usize →
    Result (Array Std.U64 6#usize)

opaque low.aarch64.bignum_montsqr_p384.bignum_montsqr_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.aarch64.bignum_neg_p384.bignum_neg_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.aarch64.bignum_tomont_p384.bignum_tomont_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.aarch64.p384_montjdouble.p384_montjdouble
  :
  Array Std.U64 18#usize → Array Std.U64 18#usize → Result (Array Std.U64
    18#usize)

opaque low.aarch64.p384_montjmixadd.p384_montjmixadd
  :
  Array Std.U64 18#usize → Array Std.U64 18#usize → Array Std.U64 12#usize
    → Result (Array Std.U64 18#usize)

opaque low.aarch64.p384_montjscalarmul.p384_montjscalarmul
  :
  Array Std.U64 18#usize → Array Std.U64 6#usize → Array Std.U64 18#usize
    → Result (Array Std.U64 18#usize)

opaque low.aarch64.bignum_mod_n384.bignum_mod_n384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.aarch64.p384_montjadd.p384_montjadd
  :
  Array Std.U64 18#usize → Array Std.U64 18#usize → Array Std.U64 18#usize
    → Result (Array Std.U64 18#usize)

/-! Whether the CPU runs pyca/verified-garbage's P-384 `d·G`, for key
generation and ECDSA's nonces, and its ECDSA verification, which read no
input, and its routines behind their Rust wrappers, whose contracts
`Rind.Aarch64.VgP384` states. -/

opaque low.aarch64.p384_vg.MulBase.check
  : Result (Option low.aarch64.p384_vg.MulBase)

opaque low.aarch64.p384_vg.MulBase.public_key
  : low.aarch64.p384_vg.MulBase → Array Std.U8 48#usize →
    Result (Option (Array Std.U8 97#usize))

opaque low.aarch64.p384_vg.Verify.check
  : Result (Option low.aarch64.p384_vg.Verify)

opaque low.aarch64.p384_vg.Verify.ecdsa_verify
  :
  low.aarch64.p384_vg.Verify → Array Std.U8 97#usize → Array Std.U8 48#usize →
    Array Std.U8 96#usize → Result Bool

/-- P-256's ECDSA key generation, which the signing theorems model. -/
opaque high.curve.P256.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.generate_random_key
  {T0 : Type _} (midrngRandomSourceInst : mid.rng.RandomSource T0) :
  T0 → Result ((core.result.Result mid.p256.StaticPrivateKey error.Error) × T0)

/-- P-384's ECDSA key generation, which the signing theorems model. -/
opaque high.curve.P384.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.generate_random_key
  {T0 : Type _} (midrngRandomSourceInst : mid.rng.RandomSource T0) :
  T0 → Result ((core.result.Result mid.p384.StaticPrivateKey error.Error) × T0)

/-- P-521's ECDSA key generation, which the signing theorems model. -/
opaque high.curve.P521.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.generate_random_key
  {T0 : Type _} (midrngRandomSourceInst : mid.rng.RandomSource T0) :
  T0 → Result ((core.result.Result mid.p521.StaticPrivateKey error.Error) × T0)

/-! The RFC 6979 generator an ECDSA signature draws its nonces from. -/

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

/-! P-256, P-384, and P-521 key generation, which draw through a `dyn RandomSource`:
`Rind.Aarch64.{P256,P384,P521}Dispatch` model them. -/

opaque mid.p256.PrivateKey.new_random
  : Result (core.result.Result mid.p256.PrivateKey error.Error)

opaque mid.p384.PrivateKey.new_random
  : Result (core.result.Result mid.p384.PrivateKey error.Error)

opaque mid.p521.PrivateKey.new_random
  : Result (core.result.Result mid.p521.PrivateKey error.Error)

/-! P-521's scalar drawn from the system's random source through a
`dyn RandomSource`, which its protocols' theorems take as an input. -/

opaque mid.p521.Scalar.random : Result (core.result.Result mid.p521.Scalar error.Error)

/-! Whether the CPU runs pyca/verified-garbage's P-256, which reads no input,
and its routines behind their Rust wrappers, whose contracts
`Rind.Aarch64.VgP256` states. -/

opaque low.aarch64.p256_vg.P256.check : Result (Option low.aarch64.p256_vg.P256)

opaque low.aarch64.p256_vg.P256.check_public_key : Result (Option low.aarch64.p256_vg.P256)

opaque low.aarch64.p256_vg.P256.public_key
  : low.aarch64.p256_vg.P256 → Array Std.U8 32#usize → Result (Option (Array Std.U8 65#usize))

opaque low.aarch64.p256_vg.P256.ecdh
  :
  low.aarch64.p256_vg.P256 → Array Std.U8 32#usize → Array Std.U8 65#usize → Result (Option
    (Array Std.U8 32#usize))

opaque low.aarch64.p256_vg.P256.verify
  :
  low.aarch64.p256_vg.P256 → Array Std.U8 65#usize → Array Std.U8 32#usize → Array Std.U8
    64#usize → Result Bool

/-- `high::ecdsa::der_to_fixed`, DER ECDSA signatures' decoding, which every
target runs as the same Rust and so translates once, in `Rind.Der`, where
`Rind.Der.EcdsaSig` proves it. -/
def high.ecdsa.der_to_fixed : Slice Std.U8 → Slice Std.U8 → Result (Bool × Slice Std.U8) :=
  rind.der.high.ecdsa.der_to_fixed

/-- An `ObjectId` of `Rind.Der`'s, as this translation's. -/
def oidOfDer (o : rind.der.high.asn1.ObjectId) : high.asn1.ObjectId := ⟨o.buf, o.used⟩

/-- An `ObjectId`, as `Rind.Der`'s. -/
def oidToDer (o : high.asn1.ObjectId) : rind.der.high.asn1.ObjectId := ⟨o.buf, o.used⟩

/-- A `sec1::decode` or `decode_pkcs8` result of `Rind.Der`'s, as this
translation's. -/
def decodedOfDer : core.result.Result rind.der.high.sec1.Decoded rind.der.error.Error →
    core.result.Result high.sec1.Decoded error.Error
  | .Ok d => .Ok ⟨d.private_key, d.public_key⟩
  | .Err e => .Err (errOfDer e)

/-- `sec1::decode`, `Rind.Der`'s. -/
def high.sec1.decode (der : Slice Std.U8) (curve : high.asn1.ObjectId) :
    Result (core.result.Result high.sec1.Decoded error.Error) := do
  let r ← rind.der.high.sec1.decode der (oidToDer curve)
  ok (decodedOfDer r)

/-- `sec1::decode_pkcs8`, `Rind.Der`'s. -/
def high.sec1.decode_pkcs8 (der : Slice Std.U8) (curve : high.asn1.ObjectId) :
    Result (core.result.Result high.sec1.Decoded error.Error) := do
  let r ← rind.der.high.sec1.decode_pkcs8 der (oidToDer curve)
  ok (decodedOfDer r)

/-- `P256::oid`, `Rind.Der`'s `id_prime256v1`; its clone is the identity. -/
def high.curve.P256.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.oid :
    Result high.asn1.ObjectId := do
  let o ← rind.der.high.asn1.oid.id_prime256v1
  ok (oidOfDer o)

/-- `P384::oid`, `Rind.Der`'s `secp384r1`; its clone is the identity. -/
def high.curve.P384.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.oid :
    Result high.asn1.ObjectId := do
  let o ← rind.der.high.asn1.oid.secp384r1
  ok (oidOfDer o)

/-- `P521::oid`, `Rind.Der`'s `secp521r1`; its clone is the identity. -/
def high.curve.P521.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.oid :
    Result high.asn1.ObjectId := do
  let o ← rind.der.high.asn1.oid.secp521r1
  ok (oidOfDer o)

end rind.aarch64.nist
