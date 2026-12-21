module
public import Rind.Core
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
# Xtensa's word cast

Aeneas translates Poly1305's aligned word load around the two lines it cannot:
the borrow's address and the raw pointer cast. `admin/prove` compares this
quote to the Rust.

```rust
fn address(bytes: &[u8]) -> usize {
    bytes.as_ptr().addr()
}

unsafe fn words(bytes: &[u8]) -> &[u32] {
    // SAFETY: the caller's `bytes` is aligned for `u32` and holds
    // `bytes.len()` initialized bytes, at least `bytes.len() / 4` words, and
    // every bit pattern is a `u32`. The words borrow `bytes`.
    unsafe { core::slice::from_raw_parts(bytes.as_ptr().cast::<u32>(), bytes.len() / 4) }
}

```
-/

namespace rind.mcu

/-- Where a borrow starts. Aeneas identifies slices by value, so the block
proof holds for any address, even different ones for equal slices. -/
opaque poly.address : Slice Std.U8 → Std.Usize

def low.generic.poly1305_32.words.address (s : Slice Std.U8) : Result Std.Usize :=
  ok (poly.address s)

/-- Xtensa is little-endian: the cast reads one word per four whole bytes. -/
def low.generic.poly1305_32.words.words (s : Slice Std.U8) : Result (Slice Std.U32) := do
  let (words, _) ← core.slice.Slice.as_chunks 4#usize s
  ok (Slice.from (words.val.map core.num.U32.from_le_bytes) (by rw [List.length_map]; exact words.property))

end rind.mcu
