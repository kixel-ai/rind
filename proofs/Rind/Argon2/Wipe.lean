module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.Types
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
The verification scratch is a byte slice. The assembly stores vector zeros,
then complete eight-byte zeros, then single bytes up to the end of the
allocation. The length of a Rust byte slice fits in isize, so the signed
loop tests agree with these counts. This models the stores, not Drop.

```rust
pub(crate) fn zeroise<T: Zeroable>(v: &mut [T]) {
    // SAFETY: `v` is `size_of_val(v)` writable bytes, and `T: Zeroable`
    // makes all-zero bytes a valid `T`.
    unsafe { zero_bytes(v.as_mut_ptr().cast(), size_of_val(v)) };
}

pub(in crate::low) unsafe fn zero_bytes(ptr: *mut u8, len: usize) {
    match HaveAvx2::check() {
        // SAFETY: the caller's guarantee, and the token proves AVX2
        Some(_) => unsafe { zero_bytes_avx2(ptr, len) },
        // SAFETY: the caller's guarantee, and every x86_64 CPU has SSE2
        None => unsafe { zero_bytes_sse2(ptr, len) },
    }
}

unsafe fn zero_bytes_avx2(ptr: *mut u8, len: usize) {
    // Typed so rustc sees a 256-bit register written and ends the function
    // with `vzeroupper`, sparing the SSE code that runs next a transition.
    let _zero: __m256i;
    // SAFETY: writes to `len` bytes at `ptr`, which the caller guarantees
    unsafe {
        core::arch::asm!(
            "       vpxor   {zero}, {zero}, {zero}",
            // by-32 loop
            "   2:  cmp {len}, 32",
            "       jl  3f",
            "       vmovdqu [{ptr}], {zero}",
            "       add {ptr}, 32",
            "       sub {len}, 32",
            "       jmp 2b",
            // by-8 loop
            "   3:  cmp {len}, 8",
            "       jl  4f",
            "       mov qword ptr [{ptr}], 0",
            "       add {ptr}, 8",
            "       sub {len}, 8",
            "       jmp 3b",
            // by-1 loop
            "   4:  sub {len}, 1",
            "       jl  5f",
            "       mov byte ptr [{ptr}], 0",
            "       add {ptr}, 1",
            "       jmp 4b",
            "   5:  ",

            ptr = inout(reg) ptr => _,
            len = inout(reg) len => _,

            zero = out(ymm_reg) _zero,
        )
    }
}

unsafe fn zero_bytes_sse2(ptr: *mut u8, len: usize) {
    // SAFETY: writes to `len` bytes at `ptr`, which the caller guarantees
    unsafe {
        core::arch::asm!(
            "       pxor    {zero}, {zero}",
            // by-16 loop
            "   2:  cmp {len}, 16",
            "       jl  3f",
            "       movdqu  [{ptr}], {zero}",
            "       add {ptr}, 16",
            "       sub {len}, 16",
            "       jmp 2b",
            // by-8 loop
            "   3:  cmp {len}, 8",
            "       jl  4f",
            "       mov qword ptr [{ptr}], 0",
            "       add {ptr}, 8",
            "       sub {len}, 8",
            "       jmp 3b",
            // by-1 loop
            "   4:  sub {len}, 1",
            "       jl  5f",
            "       mov byte ptr [{ptr}], 0",
            "       add {ptr}, 1",
            "       jmp 4b",
            "   5:  ",

            ptr = inout(reg) ptr => _,
            len = inout(reg) len => _,

            // clobbers
            zero = out(xmm_reg) _,
        )
    }
}

pub(in crate::low) unsafe fn zero_bytes(ptr: *mut u8, len: usize) {
    // SAFETY: inline assembly.
    unsafe {
        core::arch::asm!(
            "       eor {zero}.16b, {zero}.16b, {zero}.16b",
            // by-16 loop
            "   2:  cmp {len}, #16",
            "       blt 3f",
            "       st1 {{{zero}.16b}}, [{ptr}]",
            "       add {ptr}, {ptr}, #16",
            "       sub {len}, {len}, #16",
            "       b 2b",
            // by-8 loop
            "   3:  cmp {len}, #8",
            "       blt 4f",
            "       str xzr, [{ptr}], #8",
            "       sub {len}, {len}, #8",
            "       b 3b",
            // by-1 loop
            "   4:  subs {len}, {len}, #1",
            "       blt 5f",
            "       strb wzr, [{ptr}], #1",
            "       b 4b",
            "   5:  ",

            ptr = inout(reg) ptr => _,
            len = inout(reg) len => _,

            // clobbers
            zero = out(vreg) _,
        )
    }
}

```
-/

namespace rind.argon2

inductive Width where
  | narrow
  | wide

def Width.bytes : Width → Nat
  | .narrow => 16
  | .wide => 32

/-- Each step consumes one store. The remaining length only decreases,
so a skipped vector or eight-byte loop can never resume. -/
def wipe (width : Width) (n : Nat) : List U8 :=
  if width.bytes ≤ n then List.replicate width.bytes 0#u8 ++ wipe width (n - width.bytes)
  else if 8 ≤ n then List.replicate 8 0#u8 ++ wipe width (n - 8)
  else if 0 < n then 0#u8 :: wipe width (n - 1)
  else []
termination_by n
decreasing_by
  all_goals have : 0 < width.bytes := by cases width <;> decide
  all_goals omega

theorem wipe_eq (width : Width) (n : Nat) : wipe width n = List.replicate n 0#u8 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have : 0 < width.bytes := by cases width <;> decide
    rw [wipe]
    split_ifs with hv hd hb
    · rw [ih _ (by omega), ← List.replicate_add, Nat.add_sub_of_le hv]
    · rw [ih _ (by omega), ← List.replicate_add, Nat.add_sub_of_le hd]
    · rw [ih _ (by omega), ← List.replicate_succ, Nat.sub_add_cancel hb]
    · rw [show n = 0 by omega]; rfl

end rind.argon2
