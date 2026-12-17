module
public import Rind.X86_64.Funs
public import Rind.X86_64.Curve25519.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
The functions the x86_64 Curve25519 translation, `Rind.X86_64.Curve25519.Funs`,
leaves opaque beyond those the target's translation and
`Rind.X86_64.FunsExternal` define: none. `admin/prove` writes the aarch64 copy
by renaming the target.
-/

namespace rind.x86_64

open rind.x86_64.curve25519

end rind.x86_64
