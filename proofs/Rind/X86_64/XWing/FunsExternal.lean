module
public import Rind.X86_64.MlKem.Funs
public import Rind.X86_64.Curve25519.Funs
public import Rind.X86_64.XWing.Types
@[expose] public section
set_option linter.dupNamespace false

/-! The functions the x86_64 X-Wing translation, `Rind.X86_64.XWing.Funs`,
leaves opaque, which the target's translation, ML-KEM's, and X25519's define.
`admin/prove` writes the other targets' copies by renaming the target. -/

namespace rind.x86_64

open rind.x86_64.mlkem rind.x86_64.curve25519

end rind.x86_64
