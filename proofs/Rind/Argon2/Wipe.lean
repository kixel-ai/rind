module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.Types
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
The verification scratch is a byte slice. The 64-bit targets' assembly stores
vector zeros, then complete eight-byte zeros, then single bytes up to the end
of the allocation. armv7's stores four zero words, then single ones, then
bytes. The unsigned guards admit a store only when its full width
fits. This models the stores, not Drop.

```rust
pub(crate) fn zeroise<T: Zeroable>(v: &mut [T]) {
    // SAFETY: `v` is `size_of_val(v)` writable bytes, and `T: Zeroable`
    // makes all-zero bytes a valid `T`.
    unsafe { zero_bytes(v.as_mut_ptr().cast(), size_of_val(v)) };
}

pub(in crate::low) unsafe extern "C" fn zero_bytes(ptr: *mut u8, len: usize) {
    match HaveAvx2::check() {
        // SAFETY: the caller's guarantee, and the token proves AVX2
        Some(_) => unsafe { zero_bytes_avx2(ptr, len) },
        // SAFETY: the caller's guarantee, and every x86_64 CPU has SSE2
        None => unsafe { zero_bytes_sse2(ptr, len) },
    }
}

unsafe fn zero_bytes_avx2(ptr: *mut u8, len: usize) {
    // A typed output tells rustc to emit vzeroupper before returning.
    let _zero: __m256i;
    // SAFETY: each unsigned guard admits only a full store in the caller's
    // writable range. Fixed registers bind the whole routine to RindIsa.
    unsafe {
        core::arch::asm!(
            "vpxor ymm0, ymm0, ymm0",
            "xor eax, eax",
            "cmp rsi, 32",
            "jb 3f",
            "2: vmovdqu [rdi], ymm0",
            "add rdi, 32",
            "sub rsi, 32",
            "cmp rsi, 32",
            "jae 2b",
            "3:",
            "cmp rsi, 8",
            "jb 5f",
            "4: mov [rdi], rax",
            "add rdi, 8",
            "sub rsi, 8",
            "cmp rsi, 8",
            "jae 4b",
            "5:",
            "cmp rsi, 1",
            "jb 7f",
            "6: mov [rdi], al",
            "add rdi, 1",
            "sub rsi, 1",
            "cmp rsi, 1",
            "jae 6b",
            "7:",
            inout("rdi") ptr => _,
            inout("rsi") len => _,
            out("rax") _,
            out("ymm0") _zero,
            options(nostack),
        );
    }
}

unsafe fn zero_bytes_sse2(ptr: *mut u8, len: usize) {
    // SAFETY: each unsigned guard admits only a full store in the caller's
    // writable range. Fixed registers bind the whole routine to RindIsa.
    unsafe {
        core::arch::asm!(
            "pxor xmm0, xmm0",
            "xor eax, eax",
            "cmp rsi, 16",
            "jb 3f",
            "2: movdqu [rdi], xmm0",
            "add rdi, 16",
            "sub rsi, 16",
            "cmp rsi, 16",
            "jae 2b",
            "3:",
            "cmp rsi, 8",
            "jb 5f",
            "4: mov [rdi], rax",
            "add rdi, 8",
            "sub rsi, 8",
            "cmp rsi, 8",
            "jae 4b",
            "5:",
            "cmp rsi, 1",
            "jb 7f",
            "6: mov [rdi], al",
            "add rdi, 1",
            "sub rsi, 1",
            "cmp rsi, 1",
            "jae 6b",
            "7:",
            inout("rdi") ptr => _,
            inout("rsi") len => _,
            out("rax") _,
            out("xmm0") _,
            options(nostack),
        );
    }
}

pub(in crate::low) unsafe extern "C" fn zero_bytes(ptr: *mut u8, len: usize) {
    // SAFETY: each unsigned guard admits only a full store in the caller's
    // writable range. Fixed registers bind the whole routine to RindIsa.
    unsafe {
        core::arch::asm!(
            "movi v0.2d, #0",
            "eor x2, x2, x2",
            "cmp x1, #16",
            "b.lo 3f",
            "2: str q0, [x0]",
            "add x0, x0, #16",
            "sub x1, x1, #16",
            "cmp x1, #16",
            "b.hs 2b",
            "3:",
            "cmp x1, #8",
            "b.lo 5f",
            "4: str x2, [x0]",
            "add x0, x0, #8",
            "sub x1, x1, #8",
            "cmp x1, #8",
            "b.hs 4b",
            "5:",
            "cmp x1, #1",
            "b.lo 7f",
            "6: strb w2, [x0]",
            "add x0, x0, #1",
            "sub x1, x1, #1",
            "cmp x1, #1",
            "b.hs 6b",
            "7:",
            inout("x0") ptr => _,
            inout("x1") len => _,
            out("x2") _,
            out("v0") _,
            options(nostack),
        );
    }
}

pub(in crate::low) unsafe fn zero_bytes(ptr: *mut u8, len: usize) {
    // ARMv7 Linux and Android allow unaligned word stores, so the by-16 loop
    // needs no aligned start.
    //
    // SAFETY: inline assembly. all written registers are listed as clobbers.
    unsafe {
        core::arch::asm!(
            // by-16 loop
            "   2:  subs {len}, {len}, #16",
            "       blo 3f",
            "       str {zero}, [{ptr}], #4",
            "       str {zero}, [{ptr}], #4",
            "       str {zero}, [{ptr}], #4",
            "       str {zero}, [{ptr}], #4",
            "       b 2b",
            // by-4 loop, over the 0 to 15 bytes left
            "   3:  add {len}, {len}, #16",
            "   4:  subs {len}, {len}, #4",
            "       blo 5f",
            "       str {zero}, [{ptr}], #4",
            "       b 4b",
            // by-1 loop, over the 0 to 3 bytes left
            "   5:  add {len}, {len}, #4",
            "   6:  subs {len}, {len}, #1",
            "       blo 7f",
            "       strb {zero}, [{ptr}], #1",
            "       b 6b",
            "   7:",

            ptr = inout(reg) ptr => _,
            len = inout(reg) len => _,
            zero = in(reg) 0u32,
            options(nostack),
        )
    }
}

```
-/

namespace rind.argon2

inductive Width where
  | narrow
  | wide
  | words

/-- The bytes each pass of the first loop zeroes: a vector, or armv7's four words. -/
def Width.bytes : Width → Nat
  | .narrow => 16
  | .wide => 32
  | .words => 16

/-- The bytes each pass of the second loop zeroes: one general register. -/
def Width.register : Width → Nat
  | .narrow | .wide => 8
  | .words => 4

/-- The lengths the model takes stay below this. armv7 passes the length in a
32-bit register, which every armv7 slice's fits, but Lean's `usize` may be 64
bits wide. -/
def Width.limit : Width → Nat
  | .narrow | .wide => 2 ^ 63
  | .words => 2 ^ 32

theorem Width.le_limit (width : Width) : 2 ^ 32 ≤ width.limit := by cases width <;> decide

/-- Each step consumes one pass of a loop. The remaining length only decreases,
so a skipped vector or register loop can never resume. -/
def wipe (width : Width) (n : Nat) : List U8 :=
  if width.bytes ≤ n then List.replicate width.bytes 0#u8 ++ wipe width (n - width.bytes)
  else if width.register ≤ n then
    List.replicate width.register 0#u8 ++ wipe width (n - width.register)
  else if 0 < n then 0#u8 :: wipe width (n - 1)
  else []
termination_by n
decreasing_by
  all_goals have : 0 < width.bytes := by cases width <;> decide
  all_goals have : 0 < width.register := by cases width <;> decide
  all_goals omega

theorem wipe_eq (width : Width) (n : Nat) : wipe width n = List.replicate n 0#u8 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have : 0 < width.bytes := by cases width <;> decide
    have : 0 < width.register := by cases width <;> decide
    rw [wipe]
    split_ifs with hv hd hb
    · rw [ih _ (by omega), ← List.replicate_add, Nat.add_sub_of_le hv]
    · rw [ih _ (by omega), ← List.replicate_add, Nat.add_sub_of_le hd]
    · rw [ih _ (by omega), ← List.replicate_succ, Nat.sub_add_cancel hb]
    · rw [show n = 0 by omega]; rfl

end rind.argon2
