module
public import Rind.Portable.Funs
public import Rind.Portable.DerLink
public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.portable

/-! The NIST curves share the agreement enum but lie outside the X25519 proof. -/

namespace high.curve.P256.Insts.RindHighAgreementAgreePrivateKey
opaque random : Result (core.result.Result mid.p256.PrivateKey error.Error)
opaque load : high.agreement.Algorithm → high.agreement.Source →
  Result (core.result.Result (mid.p256.PrivateKey × high.agreement.PublicKey) error.Error)
opaque wrap : mid.p256.PrivateKey → Result high.agreement.Private
opaque encode_public : mid.p256.PrivateKey → high.agreement.Algorithm → Result high.agreement.PublicKey
opaque agree : mid.p256.PrivateKey → high.agreement.PublicKey → Result (core.result.Result high.agreement.Secret error.Error)
opaque encode_pkcs8 : mid.p256.PrivateKey → Slice Std.U8 → Slice Std.U8 →
  Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))
opaque encode_scalar : mid.p256.PrivateKey → Slice Std.U8 →
  Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))
opaque parse_public : high.agreement.Algorithm → Slice Std.U8 →
  Result (core.result.Result high.agreement.PublicKey error.Error)
end high.curve.P256.Insts.RindHighAgreementAgreePrivateKey

namespace high.curve.P384.Insts.RindHighAgreementAgreePrivateKey
opaque random : Result (core.result.Result mid.p384.PrivateKey error.Error)
opaque load : high.agreement.Algorithm → high.agreement.Source →
  Result (core.result.Result (mid.p384.PrivateKey × high.agreement.PublicKey) error.Error)
opaque wrap : mid.p384.PrivateKey → Result high.agreement.Private
opaque encode_public : mid.p384.PrivateKey → high.agreement.Algorithm → Result high.agreement.PublicKey
opaque agree : mid.p384.PrivateKey → high.agreement.PublicKey → Result (core.result.Result high.agreement.Secret error.Error)
opaque encode_pkcs8 : mid.p384.PrivateKey → Slice Std.U8 → Slice Std.U8 →
  Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))
opaque encode_scalar : mid.p384.PrivateKey → Slice Std.U8 →
  Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))
opaque parse_public : high.agreement.Algorithm → Slice Std.U8 →
  Result (core.result.Result high.agreement.PublicKey error.Error)
end high.curve.P384.Insts.RindHighAgreementAgreePrivateKey

namespace high.curve.P521.Insts.RindHighAgreementAgreePrivateKey
opaque random : Result (core.result.Result mid.p521.PrivateKey error.Error)
opaque load : high.agreement.Algorithm → high.agreement.Source →
  Result (core.result.Result (mid.p521.PrivateKey × high.agreement.PublicKey) error.Error)
opaque wrap : mid.p521.PrivateKey → Result high.agreement.Private
opaque encode_public : mid.p521.PrivateKey → high.agreement.Algorithm → Result high.agreement.PublicKey
opaque agree : mid.p521.PrivateKey → high.agreement.PublicKey → Result (core.result.Result high.agreement.Secret error.Error)
opaque encode_pkcs8 : mid.p521.PrivateKey → Slice Std.U8 → Slice Std.U8 →
  Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))
opaque encode_scalar : mid.p521.PrivateKey → Slice Std.U8 →
  Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))
opaque parse_public : high.agreement.Algorithm → Slice Std.U8 →
  Result (core.result.Result high.agreement.PublicKey error.Error)
end high.curve.P521.Insts.RindHighAgreementAgreePrivateKey

opaque high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.encode_pkcs8
  : mid.x25519.PrivateKey → Slice Std.U8 → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

opaque high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.encode_scalar
  : mid.x25519.PrivateKey → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

end rind.portable
