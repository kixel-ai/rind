module
public import Rind.X86_64.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The rind types the x86_64 Curve25519, Ed25519, and Ristretto255 translation
(`Rind.X86_64.Curve25519.Funs`) leaves opaque, beyond the target's shared ones
in `Rind.X86_64.Types`. -/

namespace rind.x86_64.curve25519

/-- The token proving the CPU runs pyca/verified-garbage's AVX-512 IFMA X25519
and Ed25519, which no proof here covers. -/
opaque low.x86_64.curve25519_ifma.Curve25519Ifma : Type

/-- The token proving the CPU runs the AVX-IFMA re-encoding of
pyca/verified-garbage's X25519 and Ed25519 verification. -/
opaque low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma : Type

end rind.x86_64.curve25519
