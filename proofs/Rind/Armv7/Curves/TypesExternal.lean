module
public import Rind.Armv7.Curve25519.Types
public import Rind.Armv7.Nist.Types
@[expose] public section

/-! The types the armv7 cross-curve translation, `Rind.Armv7.Curves.Funs`,
leaves opaque, which it reaches as its sibling families' translations and the
target's define them: `admin/prove` opens the siblings' namespaces in the
translation, below its own and the target's. -/
