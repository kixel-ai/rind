module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.Backend
public import Rind.Argon2.Block
public import Rind.X86_64.Argon2Ssse3Correct
public import Rind.Argon2Avx2.Funs
public import Rind.X86_64.Abi
public import Rind.X86_64.Argon2Avx2Correct
public import Rind.X86_64.Argon2Avx512Correct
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
            Self::Avx512(_) => {
                let (dst, xor_dst) = match out {
                    Argon2Out::Set(dst) => (dst.as_mut_ptr().cast(), 0usize),
                    Argon2Out::Xor(dst) => (core::ptr::from_mut(dst).cast(), 1usize),
                };
                // SAFETY: the dispatch token proves AVX-512F and all pointers name full blocks.
                unsafe {
                    compress_avx512_asm(dst, x.0.as_ptr().cast(), y.0.as_ptr().cast(), xor_dst)
                };
            }
            Self::Avx2(_) => {
                let (dst, xor_dst) = match out {
                    Argon2Out::Set(dst) => (dst.as_mut_ptr().cast(), 0usize),
                    Argon2Out::Xor(dst) => (core::ptr::from_mut(dst).cast(), 1usize),
                };
                // SAFETY: the dispatch token proves AVX2 and all pointers name full blocks.
                unsafe {
                    compress_avx2_asm(dst, x.0.as_ptr().cast(), y.0.as_ptr().cast(), xor_dst)
                };
            }
            Self::Ssse3(_) => {
                let (dst, xor_dst) = match out {
                    Argon2Out::Set(dst) => (dst.as_mut_ptr().cast(), 0usize),
                    Argon2Out::Xor(dst) => (core::ptr::from_mut(dst).cast(), 1usize),
                };
                // SAFETY: the dispatch token proves SSSE3 and all pointers name full blocks.
                unsafe {
                    compress_ssse3_asm(dst, x.0.as_ptr().cast(), y.0.as_ptr().cast(), xor_dst)
                };
            }
            Self::Portable => portable(x, y, out),
        }
    }

```
-/

namespace Rind.Argon2.Avx512
open rind.x86_64.argon2avx512asm rind.argon2.low.generic.argon2

theorem compress_spec (x y : Argon2Block) (out : Option Argon2Block) :
    compress x y out = ok (result x y out) := by
  have run : WP.spec (compress x y out) (fun r => r = result x y out) := by
    refine rind.x86_64.sysv_x86_64_call.argon2 (.argon2Avx512 x y out) _ ?_
    intro s hs
    obtain ⟨tr, t, ex, frame, eq⟩ := correct hs
    refine ⟨tr, t, ex, frame, ?_⟩
    intro r read
    change load r = blockAt t.vg.mem (s.vg.gpr .rdi) at read
    exact (store_load r).symm.trans ((congrArg store (read.trans eq)).trans (store_load _))
  obtain ⟨r, hr, he⟩ := returned run
  exact hr.trans (congrArg ok he)

end Rind.Argon2.Avx512

namespace Rind.Argon2.Avx2
open rind.x86_64.argon2avx2asm rind.argon2.low.generic.argon2

theorem compress_spec (x y : Argon2Block) (out : Option Argon2Block) :
    compress x y out = ok (result x y out) := by
  have run : WP.spec (compress x y out) (fun r => r = result x y out) := by
    refine rind.x86_64.sysv_x86_64_call.argon2 (.argon2 x y out) _ ?_
    intro s hs
    obtain ⟨tr, t, ex, frame, eq⟩ := correct hs
    refine ⟨tr, t, ex, frame, ?_⟩
    intro r read
    change load r = blockAt t.vg.mem (s.vg.gpr .rdi) at read
    exact (store_load r).symm.trans ((congrArg store (read.trans eq)).trans (store_load _))
  obtain ⟨r, hr, he⟩ := returned run
  exact hr.trans (congrArg ok he)

end Rind.Argon2.Avx2

namespace Rind.Argon2.Ssse3
open rind.x86_64.argon2ssse3asm rind.argon2.low.generic.argon2

theorem compress_spec (x y : Argon2Block) (out : Option Argon2Block) :
    compress x y out = ok (result x y out) := by
  have run : WP.spec (compress x y out) (fun r => r = result x y out) := by
    refine rind.x86_64.sysv_x86_64_call.argon2 (.argon2Ssse3 x y out) _ ?_
    intro s hs
    obtain ⟨tr, t, ex, frame, eq⟩ := correct hs
    refine ⟨tr, t, ex, frame, ?_⟩
    intro r read
    change load r = blockAt t.vg.mem (s.vg.gpr .rdi) at read
    exact (store_load r).symm.trans ((congrArg store (read.trans eq)).trans (store_load _))
  obtain ⟨r, hr, he⟩ := returned run
  exact hr.trans (congrArg ok he)

end Rind.Argon2.Ssse3

namespace Rind.Argon2.X86_64
open rind.argon2 rind.argon2avx2.low.x86_64

def kernel : argon2.Argon2Kernel → low.Argon2Kernel
  | .Avx512 _ => ⟨rind.x86_64.argon2avx512asm.compress, blockG, Avx512.compress_spec⟩
  | .Avx2 _ => ⟨rind.x86_64.argon2avx2asm.compress, blockG, Avx2.compress_spec⟩
  | .Ssse3 _ => ⟨rind.x86_64.argon2ssse3asm.compress, blockG, Ssse3.compress_spec⟩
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
  bytes a b _ := rind.x86_64.ct_compare_bytes_spec a b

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
