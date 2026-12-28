module
public import Rind.Aarch64.Types

-- quote: rind/src/low/aarch64/sha512.rs|    fn is_aligned(

@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.aarch64

opaque low.aarch64.sha3_keccak_f1600.sha3_keccak_f1600
  : Array Std.U64 25#usize → Array Std.U64 24#usize → Result (Array Std.U64 25#usize)

opaque low.aarch64.sha3_keccak_f1600_alt.sha3_keccak_f1600
  : Array Std.U64 25#usize → Array Std.U64 24#usize → Result (Array Std.U64 25#usize)

opaque low.aarch64.sha3_keccak2_f1600.sha3_keccak2_f1600
  : Array (Array Std.U64 25#usize) 2#usize → Array Std.U64 24#usize →
    Result (Array (Array Std.U64 25#usize) 2#usize)

opaque low.aarch64.sha3_keccak4_f1600.sha3_keccak4_f1600
  : Array (Array Std.U64 25#usize) 4#usize → Array Std.U64 24#usize →
    Result (Array (Array Std.U64 25#usize) 4#usize)

opaque low.aarch64.sha3_keccak4_f1600_alt.sha3_keccak4_f1600
  : Array (Array Std.U64 25#usize) 4#usize → Array Std.U64 24#usize →
    Result (Array (Array Std.U64 25#usize) 4#usize)

/-! aws-lc's SHA-512 routines, behind their Rust wrappers. -/

opaque low.aarch64.sha512.compress_hw
  :
  low.aarch64.cpu.HaveSha3 → Array Std.U64 8#usize → Slice Std.U8 → Result
    (Array Std.U64 8#usize)

opaque low.aarch64.sha512.aligned.compress_aligned
  : Array Std.U64 8#usize → low.aarch64.sha512.aligned.Aligned → Result (Array Std.U64 8#usize)

/-- Whether a slice starts at an 8-byte-aligned address, which the
translation's slices, lists of their elements, do not record. No proof assumes
anything about it, so each covers both answers. -/
opaque sha512.addressAligned : Slice Std.U8 → Bool

/-- `is_aligned`, which Aeneas cannot translate, modelled by hand: it reads
the slice's address and never fails.

```rust
    fn is_aligned(bytes: &[u8]) -> bool {
        bytes.as_ptr().cast::<u64>().is_aligned()
    }

```
-/
def low.aarch64.sha512.aligned.is_aligned (bytes : Slice Std.U8) : Result Bool :=
  ok (sha512.addressAligned bytes)

/-! aws-lc's SHA-1 routines, behind their Rust wrappers. `Rind.Aarch64.Sha1Sail`
proves both contracts on Arm's Sail model through `aapcs64_call.sha1`. -/

opaque low.aarch64.sha1.compress_hw
  :
  low.aarch64.cpu.HaveCryptoExt → Array Std.U32 5#usize → Slice Std.U8 → Result
    (Array Std.U32 5#usize)

opaque low.aarch64.sha1.compress_nohw
  : Array Std.U32 5#usize → Slice Std.U8 → Result (Array Std.U32 5#usize)

/-! aws-lc's SHA-256 routines, behind their Rust wrappers. `Rind.Aarch64.Sha256Hw`
proves both contracts from the wrapper axioms that `admin/prove lean`
generates from rind's assembly proofs. -/

opaque low.aarch64.sha256.compress_hw
  :
  low.aarch64.cpu.HaveCryptoExt → Array Std.U32 8#usize → Slice Std.U8 → Result
    (Array Std.U32 8#usize)

opaque low.aarch64.sha256.compress_nohw
  : Array Std.U32 8#usize → Slice Std.U8 → Result (Array Std.U32 8#usize)

end rind.aarch64
