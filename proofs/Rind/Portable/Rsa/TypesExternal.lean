module
public import Rind.Portable.Types
@[expose] public section

/-! The types the portable RSA translation, `Rind.Portable.Rsa.Funs`, leaves
opaque: the hash traits and contexts, signature buffer, and entry guard come
from the target's translation above. -/

namespace rind.portable

/-- An empty `WaitOnce` cell, as the translated constructors build one: the
placeholder it holds until its first use. No translated function reads one. -/
structure low.generic.wait_once.WaitOnce (T : Type) where
  placeholder : T

end rind.portable
