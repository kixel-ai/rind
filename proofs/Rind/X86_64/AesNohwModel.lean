-- Copyright (c) 2019, Google Inc.
-- SPDX-License-Identifier: ISC

module
public import Rind.X86_64.Simd
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd
set_option linter.dupNamespace false

/-!
# The memory layout of bitsliced AES on x86_64

The transmute and unaligned loads and stores preserve the bits, with the
first lane or byte lowest. `admin/prove` checks the Rust quotes. See
`UPSTREAM.md`, “Aeneas cannot translate several kinds of Rust”.

```rust
    const fn splat(mask: [u32; 4]) -> Word {
        // SAFETY: `__m128i` is 16 bytes, any bits of which are valid.
        unsafe { core::mem::transmute(mask) }
    }

    pub(super) fn compact_block(input: &[u8; 16]) -> [Word; 1] {
        // SAFETY: `input` is 16 readable bytes, and every x86_64 CPU has
        // SSE2.
        [unsafe { _mm_loadu_si128(input.as_ptr().cast()) }]
    }

    pub(super) fn uncompact_block(out: &mut [u8; 16], input: &[Word; 1]) {
        // SAFETY: `out` is 16 writable bytes, and every x86_64 CPU has SSE2.
        unsafe { _mm_storeu_si128(out.as_mut_ptr().cast(), input[0]) }
    }

```
-/

namespace rind.x86_64.symmetric.low.x86_64.aes_nohw.word

/-- A constant mask, in little-endian lane order. -/
def splat (mask : Std.Array U32 4#usize) : Result core.core_arch.x86.__m128i :=
  ok (mask.val[3]!.bv ++ mask.val[2]!.bv ++ mask.val[1]!.bv ++ mask.val[0]!.bv)

/-- On SSE2 a compact block is one register. -/
def compact_block (input : Std.Array U8 16#usize) : Result (Std.Array core.core_arch.x86.__m128i 1#usize) :=
  ok (Std.Array.make 1#usize [loadBytes input.val] (by simp))

/-- The store overwrites the entire output block. -/
def uncompact_block (_out : Std.Array U8 16#usize) (input : Std.Array core.core_arch.x86.__m128i 1#usize) :
    Result (Std.Array U8 16#usize) :=
  ok (storeBytes input.val[0]!)

end rind.x86_64.symmetric.low.x86_64.aes_nohw.word
