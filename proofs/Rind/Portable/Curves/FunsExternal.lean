module
public import Rind.Portable.Funs
public import Rind.Portable.DerLink
public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! X25519's key encoders and SPKI's decoder, which the agreement proofs do not
reach. The API's NIST curves lie outside this translation. -/

namespace rind.portable

namespace high.agreement.X25519.Insts.RindHighAgreementAlgorithmPrivateKeyArrayU832ArrayU832ArrayU832

opaque to_pkcs8 : high.agreement.Internal → mid.x25519.PrivateKey → Array Std.U8 32#usize → Result high.signature.Pkcs8

opaque to_spki : high.agreement.Internal → Array Std.U8 32#usize → Result high.signature.Spki

opaque decode_spki : high.agreement.Internal → Slice Std.U8 →
  Result (core.result.Result (Slice Std.U8) error.Error)

end high.agreement.X25519.Insts.RindHighAgreementAlgorithmPrivateKeyArrayU832ArrayU832ArrayU832

end rind.portable
