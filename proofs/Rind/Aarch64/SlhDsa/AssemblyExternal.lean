module
public import Rind.Aarch64.Funs
public import Rind.Aarch64.SlhDsa.Types
@[expose] public section
open Aeneas Aeneas.Std Result rind.aarch64.slhdsa
set_option linter.dupNamespace false

namespace rind.aarch64

/-! SLH-DSA's multi-lane hashing: the eight-way SHA-256 entry point and the
multi-way SHAKE256 glue, whose lane borrows and function-pointer dispatch
Aeneas cannot translate. `Rind.Aarch64.SlhDsaGlue` models both, quoting their
Rust, and its theorems take them to be those models (`SlhDsaGlue.Glue`). -/

/-- Whether SLH-DSA's SHAKE256 hashes eight lanes at once: always false off
x86_64. `admin/prove` fails unless this quote is still that Rust:

```rust
pub(crate) fn sha3_keccak8x_available() -> bool {
    #[cfg(rind_backend = "x86_64")]
    return super::super::x86_64::cpu::HaveAvx512Vl::check().is_some();
    #[cfg(not(rind_backend = "x86_64"))]
    false
}

```
-/
def low.generic.keccak4x.sha3_keccak8x_available : Result Bool := ok false

opaque low.aarch64.sha256x8.sha256_finish_x8 :
  Array Std.U32 8#usize → Slice (Slice Std.U8) → Array Std.U8 8#usize →
    Result (Array (Array Std.U8 32#usize) 8#usize)

opaque mid.sha3.shake256_xn {OUT : Std.Usize} {P : Std.Usize} :
  Slice (Array (Slice Std.U8) P) → Slice (Array Std.U8 OUT) →
    Result (Slice (Array Std.U8 OUT))

end rind.aarch64
