module
public import Rind.Aarch64.Funs
public import Rind.Aarch64.Aes.Types
public import Rind.Aarch64.Aes.AssemblyExternal
public import Rind.Aes

-- quote: rind/src/low/aarch64/aes_gcm.rs|fn in_low_half(

@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.aarch64.aes

/-- Lean's slices have no addresses, so `KernelBuffersLow` leaves the answer
open.

```rust
fn in_low_half(blocks: &[[u8; 16]]) -> bool {
    blocks.as_ptr().addr() < (1 << 63) - size_of_val(blocks)
}

```
-/
def low.aarch64.aes_gcm.in_low_half (blocks : Slice (Std.Array U8 16#usize)) : Result Bool :=
  ok (low.aarch64.aes_gcm.KernelBuffersLow blocks)

end rind.aarch64.aes
