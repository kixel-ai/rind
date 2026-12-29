module
public import Rind.Mcu.DerLink
public import Rind.Mcu.Funs
public import Rind.Mcu.Rsa.Types
@[expose] public section
open Aeneas Aeneas.Std Result rind.mcu.rsa
set_option linter.dupNamespace false

/-! The functions the MCU RSA translation leaves opaque, beside the
hashes, compares, entry guard, and value barrier from `Rind.Mcu.Funs`: RSA's
DER key decoding from `Rind.Der`. -/

namespace rind.mcu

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

/-- `rsa::spki_components_encryption`, `Rind.Der`'s. -/
def high.rsa.spki_components_encryption (der : Slice Std.U8) :
    Result (core.result.Result (Slice Std.U8 × Slice Std.U8) error.Error) := do
  let r ← rind.der.high.rsa.spki_components_encryption der
  ok (componentsOfDer r)

/-- `rsa::spki_components_rsa_encryption`, `Rind.Der`'s. -/
def high.rsa.spki_components_rsa_encryption (der : Slice Std.U8) :
    Result (core.result.Result (Slice Std.U8 × Slice Std.U8) error.Error) := do
  let r ← rind.der.high.rsa.spki_components_rsa_encryption der
  ok (componentsOfDer r)

/-- `Debug` for `asn1::Error`, reached only through `KeyFormatError`'s derived
`Debug`, which no proof calls. -/
opaque high.asn1.Error.Insts.CoreFmtDebug.fmt
  : high.asn1.Error → core.fmt.Formatter →
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

end rind.mcu

namespace rind.mcu.rsa

/-- `Opaque for u32`'s method, through `low::ct::opaque_u32`. -/
def U32.Insts.RindLowCtOpaque.opaque (self : Std.U32) : Result Std.U32 :=
  low.ct.opaque_u32 self

/- The encoder's Type instances carry Debug, which encoding never calls. -/
opaque high.asn1.Integer.Insts.CoreFmtDebug.fmt :
  high.asn1.Integer → core.fmt.Formatter →
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

opaque high.asn1.pkix.RSAPublicKey.Insts.CoreFmtDebug.fmt :
  high.asn1.pkix.RSAPublicKey → core.fmt.Formatter →
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

end rind.mcu.rsa
