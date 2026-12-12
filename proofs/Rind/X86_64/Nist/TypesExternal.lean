module
public import Rind.X86_64.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The rind types the x86_64 NIST curve and ECDSA translation
(`Rind.X86_64.Nist.Funs`) leaves opaque, beyond the target's shared ones in
`Rind.X86_64.Types`. `admin/prove` writes the aarch64 copy of this file by
renaming the target. -/

namespace rind.x86_64.nist

/-- The token proving the CPU runs pyca/verified-garbage's P-256, which no
proof here covers. -/
opaque low.x86_64.p256_vg.P256 : Type

/-- The token proving the CPU runs pyca/verified-garbage's P-384 `d·G`, which
no proof here covers. -/
opaque low.x86_64.p384_vg.MulBase : Type

/-- The token proving the CPU runs pyca/verified-garbage's P-384 ECDSA
verification, which no proof here covers. -/
opaque low.x86_64.p384_vg.Verify : Type

/-- The RFC 6979 generator an ECDSA signature draws its nonces from, whose output the
functional spec leaves out. -/
opaque high.hmac_drbg.Rfc6979 (H : Type _) (Clause0_Context : Type _) (Clause0_State : Type _) : Type

end rind.x86_64.nist
