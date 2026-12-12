module
public import Rind.X86_64.Curve25519.AssemblyExternal
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The rind functions the x86_64 Curve25519, Ed25519, and Ristretto255
translation (`Rind.X86_64.Curve25519.Funs`) leaves opaque, beyond its assembly
boundary (`Rind.X86_64.Curve25519.AssemblyExternal`) and `Rind.X86_64.Funs`.
`admin/prove` writes the aarch64 copy of this file by renaming the target. -/

namespace rind.x86_64.curve25519

end rind.x86_64.curve25519
