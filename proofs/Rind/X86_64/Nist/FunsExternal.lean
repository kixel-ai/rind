module
public import Rind.X86_64.Funs
public import Rind.X86_64.Nist.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
The functions the x86_64 NIST curve and ECDSA translation,
`Rind.X86_64.Nist.Funs`, leaves opaque beyond those the target's translation
and `Rind.X86_64.FunsExternal` define, in the namespace above its own, where
they keep the target's names: key generation through a `dyn RandomSource`,
RFC 6979's nonces, and the DER the curves' keys and signatures take, as
`Rind.Der`'s. `admin/prove` writes the aarch64 copy by renaming the target.
-/

namespace rind.x86_64

open rind.x86_64.nist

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

opaque mid.p256.PrivateKey.new_random
  : Result (core.result.Result mid.p256.PrivateKey error.Error)

opaque mid.p521.PrivateKey.new_random
  : Result (core.result.Result mid.p521.PrivateKey error.Error)

opaque mid.p384.PrivateKey.new_random
  : Result (core.result.Result mid.p384.PrivateKey error.Error)

opaque mid.p521.Scalar.random : Result (core.result.Result mid.p521.Scalar error.Error)

/-- `high::ecdsa::der_to_fixed`, DER ECDSA signatures' decoding, which every
target runs as the same Rust and so translates once, in `Rind.Der`, where
`Rind.Der.EcdsaSig` proves it. -/
def high.ecdsa.der_to_fixed : Slice Std.U8 → Slice Std.U8 → Result (Bool × Slice Std.U8) :=
  rind.der.high.ecdsa.der_to_fixed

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

/-! `C::oid()` clones the curve's OID, which `Rind.Der.Oid` evaluates:

```rust
    fn oid() -> asn1::ObjectId {
        asn1::oid::id_prime256v1.clone()
    }

    fn oid() -> asn1::ObjectId {
        asn1::oid::secp384r1.clone()
    }

    fn oid() -> asn1::ObjectId {
        asn1::oid::secp521r1.clone()
    }

```
-/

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

end rind.x86_64
