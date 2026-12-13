module
public import Rind.Portable.Funs
public import Rind.Portable.Rsa.Types
@[expose] public section
open Aeneas Aeneas.Std Result rind.portable.rsa
set_option linter.dupNamespace false

/-! The functions the portable RSA translation leaves opaque, beside the
hashes, compares, and entry guard from `Rind.Portable.Funs`: RSA's DER key
decoding from `Rind.Der`, and `VerifyingKey::to_pkcs1_der`. -/

namespace rind.portable

/-! RSA's DER key decoding, which every target runs as the same Rust and so
translates once, in `Rind.Der`, where `Rind.Der.Keys` proves it. Its errors
are the same enums, mapped variant to variant. -/

/-- A `high::asn1::Error` of `Rind.Der`'s, as this translation's. -/
def asn1ErrOfDer : rind.der.high.asn1.Error → high.asn1.Error
  | .UnexpectedTag => .UnexpectedTag
  | .UnexpectedEof => .UnexpectedEof
  | .UnexpectedTrailingData => .UnexpectedTrailingData
  | .NonCanonicalEncoding => .NonCanonicalEncoding
  | .UnhandledEnumValue => .UnhandledEnumValue
  | .IntegerOutOfRange => .IntegerOutOfRange
  | .IllegalNull => .IllegalNull
  | .UnsupportedLargeObjectId => .UnsupportedLargeObjectId
  | .UnsupportedLargeObjectLength => .UnsupportedLargeObjectLength
  | .UnhandledBitString => .UnhandledBitString

/-- A `KeyFormatError` of `Rind.Der`'s, as this translation's. -/
def keyErrOfDer : rind.der.error.KeyFormatError → error.KeyFormatError
  | .Asn1 e => .Asn1 (asn1ErrOfDer e)
  | .WrongLength => .WrongLength
  | .LeadingZero => .LeadingZero
  | .Compressed => .Compressed
  | .PointEncoding => .PointEncoding
  | .NotOnCurve => .NotOnCurve
  | .SmallOrder => .SmallOrder
  | .ScalarOutOfRange => .ScalarOutOfRange
  | .RsaModulus => .RsaModulus
  | .RsaExponent => .RsaExponent
  | .RsaPrimes => .RsaPrimes
  | .MultiPrimeRsa => .MultiPrimeRsa
  | .MlKemModulus => .MlKemModulus
  | .MlDsaSecretKey => .MlDsaSecretKey
  | .MismatchedMlDsaSeed => .MismatchedMlDsaSeed
  | .UnsupportedPkcs8Version => .UnsupportedPkcs8Version
  | .MismatchedPkcs8Algorithm => .MismatchedPkcs8Algorithm
  | .MismatchedPkcs8Parameters => .MismatchedPkcs8Parameters
  | .MismatchedPkcs8PublicKey => .MismatchedPkcs8PublicKey
  | .MismatchedPublicKey => .MismatchedPublicKey
  | .MismatchedRsaComponents => .MismatchedRsaComponents
  | .MismatchedSec1Curve => .MismatchedSec1Curve
  | .MismatchedSec1PublicKey => .MismatchedSec1PublicKey
  | .MismatchedSpkiAlgorithm => .MismatchedSpkiAlgorithm
  | .DuplicateIdentifier => .DuplicateIdentifier
  | .UnknownIdentifier => .UnknownIdentifier
  | .MismatchedCommitments => .MismatchedCommitments
  | .UnknownPkcs8Algorithm => .UnknownPkcs8Algorithm
  | .UnsupportedCurve => .UnsupportedCurve
  | .X25519CannotSign => .X25519CannotSign
  | .X448CannotSign => .X448CannotSign

/-- An `Error` of `Rind.Der`'s, as this translation's. -/
def errOfDer : rind.der.error.Error → error.Error
  | .WrongLength => .WrongLength
  | .KeyRejected e => .KeyRejected (keyErrOfDer e)
  | .BadSignature => .BadSignature
  | .DecryptFailed => .DecryptFailed
  | .RngFailed => .RngFailed
  | .NotEqual => .NotEqual
  | .Fault => .Fault
  | .MessageLimitReached => .MessageLimitReached
  | .Unsupported => .Unsupported
  | .OutOfMemory => .OutOfMemory

/-- An RSA modulus and exponent `Rind.Der` decoded, as this translation's
result: the same slices. -/
def componentsOfDer :
    core.result.Result (Slice Std.U8 × Slice Std.U8) rind.der.error.Error →
    core.result.Result (Slice Std.U8 × Slice Std.U8) error.Error
  | .Ok p => .Ok p
  | .Err e => .Err (errOfDer e)

/-- `rsa::pkcs1_components`, `Rind.Der`'s. -/
def high.rsa.pkcs1_components (der : Slice Std.U8) :
    Result (core.result.Result (Slice Std.U8 × Slice Std.U8) error.Error) := do
  let r ← rind.der.high.rsa.pkcs1_components der
  ok (componentsOfDer r)

/-- `rsa::spki_components`, `Rind.Der`'s. -/
def high.rsa.spki_components (der : Slice Std.U8) :
    Result (core.result.Result (Slice Std.U8 × Slice Std.U8) error.Error) := do
  let r ← rind.der.high.rsa.spki_components der
  ok (componentsOfDer r)

/-! RSA's PKCS#1 encoding, which a key keeps and no theorem reads. -/

opaque high.rsa.VerifyingKey.to_pkcs1_der
  : high.rsa.VerifyingKey → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

/-- `Debug` for `asn1::Error`, reached only through `KeyFormatError`'s derived
`Debug`, which no proof calls. -/
opaque high.asn1.Error.Insts.CoreFmtDebug.fmt
  : high.asn1.Error → core.fmt.Formatter →
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

end rind.portable
