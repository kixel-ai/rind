module
public import Rind.Portable.Types

-- quote: rind/src/low/generic/wait_once.rs|pub(crate) struct WaitOnce<T>

@[expose] public section

/-! The types the portable RSA translation, `Rind.Portable.Rsa.Funs`, leaves
opaque: the hash traits and contexts, signature buffer, and entry guard come
from the target's translation above. -/

namespace rind.portable

/-- An empty `WaitOnce` cell, as the translated constructors build one: the
placeholder it holds until its first use. No translated function reads one.
`admin/prove` fails unless this quote is still the type:

```rust
pub(crate) struct WaitOnce<T> {
    state: AtomicU32,
    value: UnsafeCell<T>,
}

```
-/
structure low.generic.wait_once.WaitOnce (T : Type) where
  placeholder : T

end rind.portable
