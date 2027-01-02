module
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
keep the target's names. The key encoders and
SPKI's decoder remain opaque: `Rind.X86_64.HpkeSetup` models `from_spki`.
`admin/prove` writes the aarch64 copy.
-/

namespace rind.x86_64

open rind.x86_64.curves rind.x86_64.curve25519 rind.x86_64.nist

namespace high.agreement.X25519.Insts.RindHighAgreementAlgorithmPrivateKeyArrayU832ArrayU832ArrayU832

opaque to_pkcs8 : high.agreement.Internal → mid.x25519.PrivateKey → Array Std.U8 32#usize → Result high.signature.Pkcs8

opaque to_spki : high.agreement.Internal → Array Std.U8 32#usize → Result high.signature.Spki

opaque decode_spki : high.agreement.Internal → Slice Std.U8 →
  Result (core.result.Result (Slice Std.U8) error.Error)

end high.agreement.X25519.Insts.RindHighAgreementAlgorithmPrivateKeyArrayU832ArrayU832ArrayU832

namespace high.agreement.EcdhP256.Insts.RindHighAgreementAlgorithmPrivateKeyPointPublicKey65ArrayU832ArrayU832

opaque to_pkcs8 : high.agreement.Internal → mid.p256.PrivateKey → high.agreement.Point mid.p256.PublicKey 65#usize → Result high.signature.Pkcs8

opaque to_spki : high.agreement.Internal → high.agreement.Point mid.p256.PublicKey 65#usize → Result high.signature.Spki

opaque decode_spki : high.agreement.Internal → Slice Std.U8 →
  Result (core.result.Result (Slice Std.U8) error.Error)

end high.agreement.EcdhP256.Insts.RindHighAgreementAlgorithmPrivateKeyPointPublicKey65ArrayU832ArrayU832

namespace high.agreement.EcdhP384.Insts.RindHighAgreementAlgorithmPrivateKeyPointPublicKey97ArrayU848ArrayU848

opaque to_pkcs8 : high.agreement.Internal → mid.p384.PrivateKey → high.agreement.Point mid.p384.PublicKey 97#usize → Result high.signature.Pkcs8

opaque to_spki : high.agreement.Internal → high.agreement.Point mid.p384.PublicKey 97#usize → Result high.signature.Spki

opaque decode_spki : high.agreement.Internal → Slice Std.U8 →
  Result (core.result.Result (Slice Std.U8) error.Error)

end high.agreement.EcdhP384.Insts.RindHighAgreementAlgorithmPrivateKeyPointPublicKey97ArrayU848ArrayU848

namespace high.agreement.EcdhP521.Insts.RindHighAgreementAlgorithmPrivateKeyPointPublicKey133ArrayU866ArrayU866

opaque to_pkcs8 : high.agreement.Internal → mid.p521.PrivateKey → high.agreement.Point mid.p521.PublicKey 133#usize → Result high.signature.Pkcs8

opaque to_spki : high.agreement.Internal → high.agreement.Point mid.p521.PublicKey 133#usize → Result high.signature.Spki

opaque decode_spki : high.agreement.Internal → Slice Std.U8 →
  Result (core.result.Result (Slice Std.U8) error.Error)

end high.agreement.EcdhP521.Insts.RindHighAgreementAlgorithmPrivateKeyPointPublicKey133ArrayU866ArrayU866

end rind.x86_64

