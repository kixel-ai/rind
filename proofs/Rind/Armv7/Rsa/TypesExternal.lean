module
public import Rind.Armv7.Types
@[expose] public section

/-! RSA shares the target's hashes, error types, entry guard, and NEON token. -/

namespace rind.armv7

/-- An empty `WaitOnce` cell, as the translated constructors build one: the
placeholder it holds until its first use. No translated function reads one. -/
structure low.generic.wait_once.WaitOnce (T : Type) where
  placeholder : T

end rind.armv7
