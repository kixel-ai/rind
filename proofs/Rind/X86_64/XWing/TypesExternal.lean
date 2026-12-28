module
public import Rind.X86_64.MlKem.Types
public import Rind.X86_64.Curve25519.Types
@[expose] public section
set_option linter.dupNamespace false

/-! The types the x86_64 X-Wing translation, `Rind.X86_64.XWing.Funs`, leaves
opaque: none beyond the target's, ML-KEM's, and X25519's. -/
