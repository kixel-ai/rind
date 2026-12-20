module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.Backend
public import Rind.Argon2.Block
public import Rind.Argon2Ssse3.Block
public import Rind.Argon2Avx2.Block
public import Rind.Argon2Avx512.Block
public import Rind.X86_64.CtEqual
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
The constructor is extracted. Its dispatch over the borrowed MaybeUninit
output is modeled here, with a proof for every arm.

```rust
use super::super::generic::argon2::{Argon2Block, Argon2Out, argon2_compress as portable};

    pub(in crate::low) fn compress(self, x: &Argon2Block, y: &Argon2Block, out: Argon2Out<'_>) {
        match self {
            // SAFETY: the token proves AVX-512F
            Self::Avx512(_) => unsafe { super::argon2_avx512::compress(x, y, out) },
            // SAFETY: the token proves AVX2
            Self::Avx2(_) => unsafe { compress_avx2(x, y, out) },
            // SAFETY: the token proves SSSE3
            Self::Ssse3(_) => unsafe { super::argon2_ssse3::compress(x, y, out) },
            Self::Portable => portable(x, y, out),
        }
    }

```
-/

namespace Rind.Argon2.X86_64
open rind.argon2 rind.argon2avx2.low.x86_64

def kernel : argon2.Argon2Kernel → low.Argon2Kernel
  | .Avx512 _ => ⟨Avx512.compress, blockG, Avx512.compress_spec⟩
  | .Avx2 _ => ⟨Avx2.compress, blockG, Avx2.compress_spec⟩
  | .Ssse3 _ => ⟨Ssse3.compress, blockG, Ssse3.compress_spec⟩
  | .Portable => ⟨portableCompress, blockG, by
      intro x y out
      obtain ⟨r, hr, he⟩ := returned (scalar_compress_spec x y out)
      exact hr.trans (congrArg ok he)⟩

local instance backend : Backend .x86_64 where
  new := do
    let k ← argon2.Argon2Kernel.new
    ok (kernel k)
  compare16 := rind.x86_64.low.x86_64.cpu.ct_compare_16
  compareBytes := rind.x86_64.low.x86_64.cpu.ct_compare_bytes
  width := if cpu.HaveAvx2.detected.isSome then .wide else .narrow

local instance comparisons : Comparisons .x86_64 where
  fixed := rind.x86_64.ct_compare_16_spec
  bytes := rind.x86_64.ct_compare_bytes_spec

theorem dispatch_spec : Dispatch := by
  obtain ⟨k, hk⟩ : ∃ k, argon2.Argon2Kernel.new = ok k := by
    simp only [argon2.Argon2Kernel.new,
      cpu.HaveAvx512ForArgon2.check, cpu.HaveAvx2.check, cpu.HaveSsse3.check, bind_ok]
    cases cpu.HaveAvx512ForArgon2.detected <;> cases cpu.HaveAvx2.detected <;>
      cases cpu.HaveSsse3.detected <;> exact ⟨_, rfl⟩
  refine ⟨kernel k, ?_, ?_⟩
  · change Aeneas.Std.bind argon2.Argon2Kernel.new (fun k => ok (kernel k)) = _
    rw [hk, bind_ok]
  · cases k <;> rfl

theorem derive_spec {params : high.argon2.Params} (hp : Legal params)
    (hfit : 2 * params.memory_kib.val ≤ Usize.size) (password salt out : Slice U8) :
    Derives params password salt out :=
  derives dispatch_spec hp hfit password salt out

theorem verify_spec {params : high.argon2.Params} (hp : Legal params)
    (hfit : 2 * params.memory_kib.val ≤ Usize.size) (password salt expected : Slice U8) :
    Verifies params password salt expected :=
  verifies dispatch_spec hp hfit password salt expected

end Rind.Argon2.X86_64
