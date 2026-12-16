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
