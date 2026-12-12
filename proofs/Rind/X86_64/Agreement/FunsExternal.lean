module
public import Rind.FrostSort
public import Rind.X86_64.Funs
public import Rind.X86_64.Curve25519.Funs
public import Rind.X86_64.Nist.Funs
public import Rind.X86_64.Agreement.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The rind functions the x86_64 cross-curve agreement translation
(`Rind.X86_64.Agreement.Funs`) leaves opaque: agreement key encodings,
`high::frost::sorted`, and bridges to the Curve25519 and NIST families.
`admin/prove` writes the aarch64 copy of this file by renaming the target. -/

namespace rind.x86_64.agreement
open rind.x86_64

/-- Whether a commitment's bytes hold an identifier: `Bytes::as_ref` panics
past the array, and `Commitments::split` short of the identifier's 32 bytes. -/
def high.frost.Commitments.holdsIdentifier (c : high.frost.Commitments) : Bool :=
  32 ≤ c.bytes.len.val ∧ c.bytes.len.val ≤ 98

/-- A commitment's identifier's place in `Identifier`'s order: its suite, then
the integer it encodes, little-endian on the edwards25519 suites. -/
def high.frost.Commitments.identifierKey (c : high.frost.Commitments) : Nat :=
  let bytes := (c.bytes.bytes.val.take 32).map (·.val)
  match c.suite with
  | .Ed25519Sha512 => rind.frostSort.littleEndian bytes
  | .Ristretto255Sha512 => 2 ^ 256 + rind.frostSort.littleEndian bytes
  | .P256Sha256 => 2 * 2 ^ 256 + rind.frostSort.littleEndian bytes.reverse

/-- `frost::sorted`, through `Rind.FrostSort`'s quoted model. -/
def high.frost.sorted (commitments : Slice high.frost.Commitments) :
    Result (core.result.Result (alloc.vec.Vec high.frost.Commitments) error.Error) := do
  let sorted ← rind.frostSort.sorted high.frost.Commitments.holdsIdentifier
    high.frost.Commitments.identifierKey commitments.val
  match sorted with
  | some l =>
    if h : l.length ≤ Usize.max then ok (.Ok (alloc.vec.Vec.from l h)) else fail .panic
  | none => ok (.Err (error.Error.KeyRejected error.KeyFormatError.DuplicateIdentifier))

/-! Agreement key encodings, whose DER no proof covers. -/

opaque high.agreement.x25519_from_pkcs8
  : high.agreement.Algorithm → Slice Std.U8 →
    Result (core.result.Result (mid.x25519.PrivateKey × high.agreement.PublicKey) error.Error)

opaque high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.encode_pkcs8
  : mid.x25519.PrivateKey → Slice Std.U8 → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

opaque high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.encode_scalar
  : mid.x25519.PrivateKey → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

opaque high.curve.P256.Insts.RindHighAgreementAgreePrivateKey.encode_pkcs8
  : mid.p256.PrivateKey → Slice Std.U8 → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

opaque high.curve.P256.Insts.RindHighAgreementAgreePrivateKey.encode_scalar
  : mid.p256.PrivateKey → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

opaque high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.encode_pkcs8
  : mid.p384.PrivateKey → Slice Std.U8 → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

opaque high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.encode_scalar
  : mid.p384.PrivateKey → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

opaque high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.encode_pkcs8
  : mid.p521.PrivateKey → Slice Std.U8 → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

opaque high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.encode_scalar
  : mid.p521.PrivateKey → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

/-! Curve25519 functions, from `Rind.X86_64.Curve25519.Funs`. -/

abbrev high.ed25519.Ed25519VerifyingKey.from_bytes := rind.x86_64.curve25519.high.ed25519.Ed25519VerifyingKey.from_bytes
abbrev high.ed25519.Ed25519VerifyingKey.verify := rind.x86_64.curve25519.high.ed25519.Ed25519VerifyingKey.verify
abbrev high.ed25519.has_small_order := rind.x86_64.curve25519.high.ed25519.has_small_order
abbrev mid.edwards25519.Point.Insts.CoreMarkerCopy := rind.x86_64.curve25519.mid.edwards25519.Point.Insts.CoreMarkerCopy
abbrev mid.edwards25519.Point.add := rind.x86_64.curve25519.mid.edwards25519.Point.add
abbrev mid.edwards25519.Point.from_bytes := rind.x86_64.curve25519.mid.edwards25519.Point.from_bytes
abbrev mid.edwards25519.Point.mul := rind.x86_64.curve25519.mid.edwards25519.Point.mul
abbrev mid.edwards25519.Point.mul_base := rind.x86_64.curve25519.mid.edwards25519.Point.mul_base
abbrev mid.edwards25519.Point.mul_by_cofactor := rind.x86_64.curve25519.mid.edwards25519.Point.mul_by_cofactor
abbrev mid.edwards25519.Point.neg := rind.x86_64.curve25519.mid.edwards25519.Point.neg
abbrev mid.edwards25519.Point.public_mul_base_add := rind.x86_64.curve25519.mid.edwards25519.Point.public_mul_base_add
abbrev mid.edwards25519.Point.public_mul_sum := rind.x86_64.curve25519.mid.edwards25519.Point.public_mul_sum
abbrev mid.edwards25519.Point.to_bytes := rind.x86_64.curve25519.mid.edwards25519.Point.to_bytes
abbrev mid.edwards25519.Scalar.Insts.RindLowGenericZeroiseZeroable := rind.x86_64.curve25519.mid.edwards25519.Scalar.Insts.RindLowGenericZeroiseZeroable
abbrev mid.edwards25519.Scalar.ONE := rind.x86_64.curve25519.mid.edwards25519.Scalar.ONE
abbrev mid.edwards25519.Scalar.from_canonical_bytes := rind.x86_64.curve25519.mid.edwards25519.Scalar.from_canonical_bytes
abbrev mid.edwards25519.Scalar.from_uniform_bytes := rind.x86_64.curve25519.mid.edwards25519.Scalar.from_uniform_bytes
abbrev mid.edwards25519.Scalar.invert := rind.x86_64.curve25519.mid.edwards25519.Scalar.invert
abbrev mid.edwards25519.Scalar.is_zero := rind.x86_64.curve25519.mid.edwards25519.Scalar.is_zero
abbrev mid.edwards25519.Scalar.mul_add := rind.x86_64.curve25519.mid.edwards25519.Scalar.mul_add
abbrev mid.edwards25519.Scalar.neg := rind.x86_64.curve25519.mid.edwards25519.Scalar.neg
abbrev mid.edwards25519.Scalar.random := rind.x86_64.curve25519.mid.edwards25519.Scalar.random
abbrev mid.edwards25519.Scalar.to_bytes := rind.x86_64.curve25519.mid.edwards25519.Scalar.to_bytes
abbrev mid.ristretto255.Element.Insts.CoreMarkerCopy := rind.x86_64.curve25519.mid.ristretto255.Element.Insts.CoreMarkerCopy
abbrev mid.ristretto255.Element.from_bytes := rind.x86_64.curve25519.mid.ristretto255.Element.from_bytes
abbrev mid.ristretto255.Element.from_uniform_bytes := rind.x86_64.curve25519.mid.ristretto255.Element.from_uniform_bytes
abbrev mid.ristretto255.Element.is_identity := rind.x86_64.curve25519.mid.ristretto255.Element.is_identity
abbrev mid.ristretto255.Element.mul := rind.x86_64.curve25519.mid.ristretto255.Element.mul
abbrev mid.ristretto255.Element.mul_base := rind.x86_64.curve25519.mid.ristretto255.Element.mul_base
abbrev mid.ristretto255.Element.public_mul_base_add := rind.x86_64.curve25519.mid.ristretto255.Element.public_mul_base_add
abbrev mid.ristretto255.Element.public_mul_sum := rind.x86_64.curve25519.mid.ristretto255.Element.public_mul_sum
abbrev mid.ristretto255.Element.to_bytes := rind.x86_64.curve25519.mid.ristretto255.Element.to_bytes
abbrev mid.x25519.PrivateKey.diffie_hellman := rind.x86_64.curve25519.mid.x25519.PrivateKey.diffie_hellman
abbrev mid.x25519.PrivateKey.from_bytes := rind.x86_64.curve25519.mid.x25519.PrivateKey.from_bytes
abbrev mid.x25519.PrivateKey.new_random := rind.x86_64.curve25519.mid.x25519.PrivateKey.new_random
abbrev mid.x25519.PrivateKey.public_key := rind.x86_64.curve25519.mid.x25519.PrivateKey.public_key
abbrev mid.x25519.PublicKey.as_bytes := rind.x86_64.curve25519.mid.x25519.PublicKey.as_bytes
abbrev mid.x25519.PublicKey.try_from_slice := rind.x86_64.curve25519.mid.x25519.PublicKey.try_from_slice

/-! NIST functions, from `Rind.X86_64.Nist.Funs`. -/

abbrev high.curve.P256.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.oid :=
  rind.x86_64.nist.high.curve.P256.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.oid
abbrev high.curve.P384.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.oid :=
  rind.x86_64.nist.high.curve.P384.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.oid
abbrev high.curve.P521.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.oid :=
  rind.x86_64.nist.high.curve.P521.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.oid
abbrev high.hmac_drbg.State.generate := rind.x86_64.nist.high.hmac_drbg.State.generate
abbrev high.hmac_drbg.State.instantiate := rind.x86_64.nist.high.hmac_drbg.State.instantiate
abbrev high.sec1.decode := rind.x86_64.nist.high.sec1.decode
abbrev high.sec1.decode_pkcs8 := rind.x86_64.nist.high.sec1.decode_pkcs8
abbrev high.sec1.is_public_key := rind.x86_64.nist.high.sec1.is_public_key
abbrev mid.p256.Point.Insts.CoreConvertFromPublicKey := rind.x86_64.nist.mid.p256.Point.Insts.CoreConvertFromPublicKey
abbrev mid.p256.Point.Insts.CoreMarkerCopy := rind.x86_64.nist.mid.p256.Point.Insts.CoreMarkerCopy
abbrev mid.p256.Point.from_compressed := rind.x86_64.nist.mid.p256.Point.from_compressed
abbrev mid.p256.Point.mul := rind.x86_64.nist.mid.p256.Point.mul
abbrev mid.p256.Point.mul_base := rind.x86_64.nist.mid.p256.Point.mul_base
abbrev mid.p256.Point.public_mul_base_add := rind.x86_64.nist.mid.p256.Point.public_mul_base_add
abbrev mid.p256.Point.public_mul_sum := rind.x86_64.nist.mid.p256.Point.public_mul_sum
abbrev mid.p256.Point.to_compressed := rind.x86_64.nist.mid.p256.Point.to_compressed
abbrev mid.p256.PrivateKey.diffie_hellman := rind.x86_64.nist.mid.p256.PrivateKey.diffie_hellman
abbrev mid.p256.PrivateKey.from_bytes := rind.x86_64.nist.mid.p256.PrivateKey.from_bytes
abbrev mid.p256.PrivateKey.new_random := rind.x86_64.nist.mid.p256.PrivateKey.new_random
abbrev mid.p256.PrivateKey.public_key_uncompressed := rind.x86_64.nist.mid.p256.PrivateKey.public_key_uncompressed
abbrev mid.p256.PublicKey.from_x962_uncompressed := rind.x86_64.nist.mid.p256.PublicKey.from_x962_uncompressed
abbrev mid.p256.Scalar.Insts.RindLowGenericZeroiseZeroable := rind.x86_64.nist.mid.p256.Scalar.Insts.RindLowGenericZeroiseZeroable
abbrev mid.p256.Scalar.as_bytes := rind.x86_64.nist.mid.p256.Scalar.as_bytes
abbrev mid.p256.Scalar.from_bytes_below_n := rind.x86_64.nist.mid.p256.Scalar.from_bytes_below_n
abbrev mid.p256.Scalar.from_bytes_checked := rind.x86_64.nist.mid.p256.Scalar.from_bytes_checked
abbrev mid.p256.Scalar.from_bytes_reduced := rind.x86_64.nist.mid.p256.Scalar.from_bytes_reduced
abbrev mid.p256.Scalar.inv := rind.x86_64.nist.mid.p256.Scalar.inv
abbrev mid.p256.Scalar.is_zero := rind.x86_64.nist.mid.p256.Scalar.is_zero
abbrev mid.p256.Scalar.mul_add := rind.x86_64.nist.mid.p256.Scalar.mul_add
abbrev mid.p256.Scalar.neg := rind.x86_64.nist.mid.p256.Scalar.neg
abbrev mid.p256.Scalar.random := rind.x86_64.nist.mid.p256.Scalar.random
abbrev mid.p256.hash_to_curve.hash_to_curve := rind.x86_64.nist.mid.p256.hash_to_curve.hash_to_curve
abbrev mid.p256.hash_to_curve.hash_to_scalar := rind.x86_64.nist.mid.p256.hash_to_curve.hash_to_scalar
abbrev mid.p384.Point.Insts.CoreConvertFromPublicKey := rind.x86_64.nist.mid.p384.Point.Insts.CoreConvertFromPublicKey
abbrev mid.p384.Point.Insts.CoreMarkerCopy := rind.x86_64.nist.mid.p384.Point.Insts.CoreMarkerCopy
abbrev mid.p384.Point.from_compressed := rind.x86_64.nist.mid.p384.Point.from_compressed
abbrev mid.p384.Point.mul := rind.x86_64.nist.mid.p384.Point.mul
abbrev mid.p384.Point.mul_base := rind.x86_64.nist.mid.p384.Point.mul_base
abbrev mid.p384.Point.public_mul_base_add := rind.x86_64.nist.mid.p384.Point.public_mul_base_add
abbrev mid.p384.Point.public_mul_sum := rind.x86_64.nist.mid.p384.Point.public_mul_sum
abbrev mid.p384.Point.to_compressed := rind.x86_64.nist.mid.p384.Point.to_compressed
abbrev mid.p384.PrivateKey.diffie_hellman := rind.x86_64.nist.mid.p384.PrivateKey.diffie_hellman
abbrev mid.p384.PrivateKey.from_bytes := rind.x86_64.nist.mid.p384.PrivateKey.from_bytes
abbrev mid.p384.PrivateKey.new_random := rind.x86_64.nist.mid.p384.PrivateKey.new_random
abbrev mid.p384.PrivateKey.public_key_uncompressed := rind.x86_64.nist.mid.p384.PrivateKey.public_key_uncompressed
abbrev mid.p384.PublicKey.from_x962_uncompressed := rind.x86_64.nist.mid.p384.PublicKey.from_x962_uncompressed
abbrev mid.p384.Scalar.as_bytes := rind.x86_64.nist.mid.p384.Scalar.as_bytes
abbrev mid.p384.Scalar.from_bytes_below_n := rind.x86_64.nist.mid.p384.Scalar.from_bytes_below_n
abbrev mid.p384.Scalar.inv := rind.x86_64.nist.mid.p384.Scalar.inv
abbrev mid.p384.Scalar.is_zero := rind.x86_64.nist.mid.p384.Scalar.is_zero
abbrev mid.p384.Scalar.mul_add := rind.x86_64.nist.mid.p384.Scalar.mul_add
abbrev mid.p384.Scalar.neg := rind.x86_64.nist.mid.p384.Scalar.neg
abbrev mid.p384.Scalar.random := rind.x86_64.nist.mid.p384.Scalar.random
abbrev mid.p384.hash_to_curve.hash_to_curve := rind.x86_64.nist.mid.p384.hash_to_curve.hash_to_curve
abbrev mid.p384.hash_to_curve.hash_to_scalar := rind.x86_64.nist.mid.p384.hash_to_curve.hash_to_scalar
abbrev mid.p521.Point.Insts.CoreConvertFromPublicKey := rind.x86_64.nist.mid.p521.Point.Insts.CoreConvertFromPublicKey
abbrev mid.p521.Point.Insts.CoreMarkerCopy := rind.x86_64.nist.mid.p521.Point.Insts.CoreMarkerCopy
abbrev mid.p521.Point.from_compressed := rind.x86_64.nist.mid.p521.Point.from_compressed
abbrev mid.p521.Point.mul := rind.x86_64.nist.mid.p521.Point.mul
abbrev mid.p521.Point.mul_base := rind.x86_64.nist.mid.p521.Point.mul_base
abbrev mid.p521.Point.public_mul_base_add := rind.x86_64.nist.mid.p521.Point.public_mul_base_add
abbrev mid.p521.Point.public_mul_sum := rind.x86_64.nist.mid.p521.Point.public_mul_sum
abbrev mid.p521.Point.to_compressed := rind.x86_64.nist.mid.p521.Point.to_compressed
abbrev mid.p521.PrivateKey.diffie_hellman := rind.x86_64.nist.mid.p521.PrivateKey.diffie_hellman
abbrev mid.p521.PrivateKey.from_bytes := rind.x86_64.nist.mid.p521.PrivateKey.from_bytes
abbrev mid.p521.PrivateKey.new_random := rind.x86_64.nist.mid.p521.PrivateKey.new_random
abbrev mid.p521.PrivateKey.public_key_uncompressed := rind.x86_64.nist.mid.p521.PrivateKey.public_key_uncompressed
abbrev mid.p521.PublicKey.from_x962_uncompressed := rind.x86_64.nist.mid.p521.PublicKey.from_x962_uncompressed
abbrev mid.p521.Scalar.as_bytes := rind.x86_64.nist.mid.p521.Scalar.as_bytes
abbrev mid.p521.Scalar.from_bytes_below_n := rind.x86_64.nist.mid.p521.Scalar.from_bytes_below_n
abbrev mid.p521.Scalar.inv := rind.x86_64.nist.mid.p521.Scalar.inv
abbrev mid.p521.Scalar.is_zero := rind.x86_64.nist.mid.p521.Scalar.is_zero
abbrev mid.p521.Scalar.mul_add := rind.x86_64.nist.mid.p521.Scalar.mul_add
abbrev mid.p521.Scalar.neg := rind.x86_64.nist.mid.p521.Scalar.neg
abbrev mid.p521.Scalar.random := rind.x86_64.nist.mid.p521.Scalar.random
abbrev mid.p521.hash_to_curve.hash_to_curve := rind.x86_64.nist.mid.p521.hash_to_curve.hash_to_curve
abbrev mid.p521.hash_to_curve.hash_to_scalar := rind.x86_64.nist.mid.p521.hash_to_curve.hash_to_scalar

end rind.x86_64.agreement
