module
public import Rind.X86_64.Curve25519.Funs
public import Rind.X86_64.Nist.Funs
public import Rind.X86_64.Curve448.Funs
public import Rind.X86_64.Curves.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
The functions the x86_64 cross-curve translation, `Rind.X86_64.Curves.Funs`,
leaves opaque beyond those its sibling families' translations, the target's,
and their `FunsExternal`s define, in the namespace above its own, where they
keep the target's names. The remaining opaque operations include the key
encoders and X448 PKCS#8 loading. `admin/prove` writes the aarch64 copy.
-/

namespace rind.x86_64

open rind.x86_64.curves rind.x86_64.curve25519 rind.x86_64.nist

/-- Resolve only the portable comb here, keeping Ed448's entry guards separate. -/
noncomputable abbrev low.generic.curve448.x448_base_mul := curve448.low.generic.curve448.x448_base_mul

opaque high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.encode_pkcs8
  : mid.x25519.PrivateKey → Slice Std.U8 → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

opaque high.agreement.x448_from_pkcs8
  : high.agreement.Algorithm → Slice Std.U8 →
    Result (core.result.Result (mid.x448.PrivateKey × high.agreement.PublicKey) error.Error)

opaque high.agreement.X448Curve.Insts.RindHighAgreementAgreePrivateKey.encode_pkcs8
  : mid.x448.PrivateKey → Slice Std.U8 → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

opaque high.curve.P256.Insts.RindHighAgreementAgreePrivateKey.encode_pkcs8
  : mid.p256.PrivateKey → Slice Std.U8 → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

opaque high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.encode_pkcs8
  : mid.p384.PrivateKey → Slice Std.U8 → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

opaque high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.encode_pkcs8
  : mid.p521.PrivateKey → Slice Std.U8 → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

end rind.x86_64

