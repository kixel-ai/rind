module
public import Rind.FrostSort
public import Rind.X86_64.Curve25519.Funs
public import Rind.X86_64.Nist.Funs
public import Rind.X86_64.Curves.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
The functions the x86_64 cross-curve translation, `Rind.X86_64.Curves.Funs`,
leaves opaque beyond those its sibling families' translations, the target's,
and their `FunsExternal`s define, in the namespace above its own, where they
keep the target's names: FROST's sort, through `Rind.FrostSort`'s quoted model,
and the agreement keys' encodings, whose DER no proof covers. `admin/prove`
writes the aarch64 copy by renaming the target.
-/

namespace rind.x86_64

open rind.x86_64.curves rind.x86_64.curve25519 rind.x86_64.nist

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

end rind.x86_64

