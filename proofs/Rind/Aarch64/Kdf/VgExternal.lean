module
public import Rind.Aarch64.Kdf.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The aarch64 KDF translation models the wipe of `Key::verify`'s derived
key, a slice of bytes. `admin/prove` imports this module into
`Rind.Aarch64.Kdf.FunsExternal`. -/

namespace rind.aarch64.kdf

/-- `low::zeroise` replaces each byte with zero.

```rust
pub fn zeroise<T: Zeroable>(v: &mut [T]) {
    let () = T::ZERO_VALID;
    // SAFETY: `v` is `size_of_val(v)` writable bytes, and `T: Zeroable`
    // makes all-zero bytes a valid `T`.
    unsafe { zero_bytes(v.as_mut_ptr().cast(), size_of_val(v)) };
}

```
-/
def low.generic.zeroise.zeroise (_inst : low.generic.zeroise.Zeroable Std.U8)
    (s : Slice Std.U8) : Result (Slice Std.U8) :=
  ok (Slice.from (List.replicate s.length 0#u8) (by simpa using s.property))

end rind.aarch64.kdf
