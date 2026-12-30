module
public import Rind.Armv7.Types

-- quote: rind/src/low/generic/wait_once.rs|pub(crate) struct WaitOnce<T>

@[expose] public section

/-! RSA shares the target's hashes, error types, entry guard, and NEON token. -/

namespace rind.armv7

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

end rind.armv7
