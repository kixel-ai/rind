module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.Backend
public import Rind.Argon2.Block
public import Rind.Armv7.CtEqual
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
armv7 has no Argon2 assembly, so every armv7 CPU, with NEON or without, runs
the portable G, which `Rind.Argon2.Block` proves from its translation. The
constructor and the call are modeled here.

```rust
pub(crate) struct Argon2Kernel;

    pub(crate) fn new() -> Self {
        Self
    }

    pub(in crate::low) fn compress(self, x: &Argon2Block, y: &Argon2Block, out: Argon2Out<'_>) {
        argon2_compress(x, y, out)
    }

```
-/

namespace Rind.Argon2.Armv7
open rind.argon2

local instance backend : Backend .armv7 where
  new := ok portableKernel
  compare16 := rind.armv7.low.arm.cpu.ct_compare_16
  compareBytes := rind.armv7.low.arm.cpu.ct_compare_bytes
  width := .words

local instance comparisons : Comparisons .armv7 where
  fixed := rind.armv7.ct_compare_16_spec
  bytes := rind.armv7.ct_compare_bytes_spec

theorem dispatch_spec : Dispatch := ⟨portableKernel, rfl, rfl⟩

/-- armv7's `usize` is 32 bits wide, so its lane columns, below twice the lane
length, fit for at most 2^31 KiB. No armv7 process can allocate that much, but
the model leaves the allocator's decision open. -/
theorem fits {params : high.argon2.Params} (h : params.memory_kib.val ≤ 2 ^ 31) :
    2 * params.memory_kib.val ≤ Usize.size := by
  rcases System.Platform.numBits_eq with hn | hn <;> simp only [Usize.size, Usize.numBits, UScalarTy.numBits, hn] <;> omega

theorem derive_spec {params : high.argon2.Params} (hp : Legal params)
    (hfit : params.memory_kib.val ≤ 2 ^ 31) (password salt out : Slice U8) :
    Derives params password salt out :=
  derives dispatch_spec hp (fits hfit) password salt out

theorem verify_spec {params : high.argon2.Params} (hp : Legal params)
    (hfit : params.memory_kib.val ≤ 2 ^ 31) (password salt expected : Slice U8) :
    Verifies params password salt expected :=
  verifies dispatch_spec hp (fits hfit) password salt expected

namespace witness

/-- The hypotheses hold at RFC 9106's second recommendation, 64 MiB over four
lanes, which the benchmark times, with a password, an eight-byte salt and a
full tag. -/
theorem api : ∃ params : high.argon2.Params, ∃ _ : Legal params, ∃ _ : params.memory_kib.val ≤ 2 ^ 31,
    ∃ _ _ _ : Slice U8, True :=
  ⟨⟨65536#u32, 3#u32, 4#u32⟩, by simp [Legal], by decide, Argon2.witness.bytes, Argon2.witness.bytes,
    Argon2.witness.tagBytes, trivial⟩

end witness

end Rind.Argon2.Armv7
