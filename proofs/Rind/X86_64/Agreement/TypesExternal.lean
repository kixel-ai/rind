module
public import Rind.X86_64.Types
public import Rind.X86_64.Curve25519.Types
public import Rind.X86_64.Nist.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The rind types the x86_64 cross-curve agreement translation
(`Rind.X86_64.Agreement.Funs`) leaves opaque: the agreement dispatch's own
opaque types, and bridges to the Curve25519 and NIST families' types.
`admin/prove` writes the aarch64 copy of this file by renaming the target. -/

namespace rind.x86_64.agreement

/-- `&'static high::agreement::Algorithm`, as `Rind.X86_64.Dispatch` models it:
which of the four statics, since `high::agreement` builds no other. -/
inductive high.agreement.Algorithm where
  | X25519
  | ECDH_P256
  | ECDH_P384
  | ECDH_P521
deriving DecidableEq

/-- A curve's key agreement functions, as `Rind.X86_64.Dispatch` models them:
nothing, since `Keyed::private_key` builds each `Ops<K::Key>` from the curve
marker `K`'s own `Agree` functions, which the model calls directly. -/
@[reducible] def high.agreement.Ops (_Key : Type) : Type := Unit

/-! Curve25519 types, from `Rind.X86_64.Curve25519.Types`. -/

abbrev mid.edwards25519.Point := rind.x86_64.curve25519.mid.edwards25519.Point
abbrev mid.edwards25519.Scalar := rind.x86_64.curve25519.mid.edwards25519.Scalar
abbrev mid.ristretto255.Element := rind.x86_64.curve25519.mid.ristretto255.Element
abbrev mid.x25519.PrivateKey := rind.x86_64.curve25519.mid.x25519.PrivateKey
abbrev mid.x25519.PublicKey := rind.x86_64.curve25519.mid.x25519.PublicKey
abbrev mid.x25519.SharedSecret := rind.x86_64.curve25519.mid.x25519.SharedSecret
abbrev high.ed25519.Ed25519VerifyingKey := rind.x86_64.curve25519.high.ed25519.Ed25519VerifyingKey

/-! NIST types, from `Rind.X86_64.Nist.Types`. -/

abbrev high.asn1.ObjectId := rind.x86_64.nist.high.asn1.ObjectId
abbrev high.sec1.Decoded := rind.x86_64.nist.high.sec1.Decoded
abbrev high.hmac_drbg.State := rind.x86_64.nist.high.hmac_drbg.State
abbrev high.curve.P256 := rind.x86_64.nist.high.curve.P256
abbrev high.curve.P384 := rind.x86_64.nist.high.curve.P384
abbrev high.curve.P521 := rind.x86_64.nist.high.curve.P521
abbrev mid.p256.Point := rind.x86_64.nist.mid.p256.Point
abbrev mid.p256.PrivateKey := rind.x86_64.nist.mid.p256.PrivateKey
abbrev mid.p256.PublicKey := rind.x86_64.nist.mid.p256.PublicKey
abbrev mid.p256.Scalar := rind.x86_64.nist.mid.p256.Scalar
abbrev mid.p256.SharedSecret := rind.x86_64.nist.mid.p256.SharedSecret
abbrev mid.p384.Point := rind.x86_64.nist.mid.p384.Point
abbrev mid.p384.PrivateKey := rind.x86_64.nist.mid.p384.PrivateKey
abbrev mid.p384.PublicKey := rind.x86_64.nist.mid.p384.PublicKey
abbrev mid.p384.Scalar := rind.x86_64.nist.mid.p384.Scalar
abbrev mid.p384.SharedSecret := rind.x86_64.nist.mid.p384.SharedSecret
abbrev mid.p521.Point := rind.x86_64.nist.mid.p521.Point
abbrev mid.p521.PrivateKey := rind.x86_64.nist.mid.p521.PrivateKey
abbrev mid.p521.PublicKey := rind.x86_64.nist.mid.p521.PublicKey
abbrev mid.p521.Scalar := rind.x86_64.nist.mid.p521.Scalar
abbrev mid.p521.SharedSecret := rind.x86_64.nist.mid.p521.SharedSecret

end rind.x86_64.agreement
