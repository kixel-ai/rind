module
public import Rind.X86_64.Types
@[expose] public section
set_option linter.dupNamespace false

/-! The types the x86_64 Curve25519 translation, `Rind.X86_64.Curve25519.Funs`,
leaves opaque, which it reaches as the target's translation and
`Rind.X86_64.TypesExternal` define them, in the namespace above its own. -/
