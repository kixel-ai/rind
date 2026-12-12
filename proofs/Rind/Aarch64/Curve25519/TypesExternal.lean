module
public import Rind.Aarch64.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The rind types the aarch64 Curve25519, Ed25519, and Ristretto255 translation
(`Rind.Aarch64.Curve25519.Funs`) leaves opaque, beyond the target's shared ones
in `Rind.Aarch64.Types`. -/

namespace rind.aarch64.curve25519

/-- x86_64's AVX-512 IFMA X25519 and Ed25519 token, which no aarch64 CPU
builds. -/
opaque low.aarch64.curve25519_ifma.Curve25519Ifma : Type

/-- x86_64's AVX-IFMA X25519 and Ed25519 token, which no aarch64 CPU builds. -/
opaque low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma : Type

end rind.aarch64.curve25519
