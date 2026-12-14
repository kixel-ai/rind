module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Neon.Types
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd
open core.core_arch.arm_shared.neon.generated core.core_arch.aarch64.neon.generated

/-!
The inline UMLALs and two literal table loads are outside Aeneas. The
low and high products are accumulated into both operands independently.

```rust
fn blamka2_umlal(
    x0: uint64x2_t,
    x1: uint64x2_t,
    y0: uint64x2_t,
    y1: uint64x2_t,
) -> (uint64x2_t, uint64x2_t) {
    // The low words of `x0` then `x1`, and the same for `y`.
    let x = vuzp1q_u32(vreinterpretq_u32_u64(x0), vreinterpretq_u32_u64(x1));
    let y = vuzp1q_u32(vreinterpretq_u32_u64(y0), vreinterpretq_u32_u64(y1));
    // `(x + xy) + (y + xy)`: one `umlal` into each input and an add, so the
    // product is two instructions deep rather than `umull`, a doubling and two
    // adds. Written in assembly because LLVM folds two `vmlal`s of one product
    // back into `umull` and adds.
    // One block, not four: LLVM's inliner charges each `asm!` as a call, and
    // four of them per BlaMka left the round out of line.
    let (mut a0, mut b0, mut a1, mut b1) = (x0, y0, x1, y1);
    // SAFETY: `umlal` and `umlal2` only read and write the named vector
    // registers; aarch64 requires NEON. Fixed latency, no data-dependent timing.
    unsafe {
        core::arch::asm!(
            "umlal {a0:v}.2d, {x:v}.2s, {y:v}.2s",
            "umlal {b0:v}.2d, {x:v}.2s, {y:v}.2s",
            "umlal2 {a1:v}.2d, {x:v}.4s, {y:v}.4s",
            "umlal2 {b1:v}.2d, {x:v}.4s, {y:v}.4s",
            a0 = inout(vreg) a0 => a0,
            b0 = inout(vreg) b0 => b0,
            a1 = inout(vreg) a1 => a1,
            b1 = inout(vreg) b1 => b1,
            x = in(vreg) x,
            y = in(vreg) y,
            options(pure, nomem, nostack, preserves_flags)
        );
    }
    (vaddq_u64(a0, b0), vaddq_u64(a1, b1))
}

    fn xor_rotr24(x: uint64x2_t, y: uint64x2_t) -> uint64x2_t {
        const TABLE: [u8; 16] = [3, 4, 5, 6, 7, 0, 1, 2, 11, 12, 13, 14, 15, 8, 9, 10];
        // SAFETY: `TABLE` is 16 bytes.
        let table = unsafe { vld1q_u8(TABLE.as_ptr()) };
        vreinterpretq_u64_u8(vqtbl1q_u8(vreinterpretq_u8_u64(veorq_u64(x, y)), table))
    }

    fn xor_rotr16(x: uint64x2_t, y: uint64x2_t) -> uint64x2_t {
        const TABLE: [u8; 16] = [2, 3, 4, 5, 6, 7, 0, 1, 10, 11, 12, 13, 14, 15, 8, 9];
        // SAFETY: `TABLE` is 16 bytes.
        let table = unsafe { vld1q_u8(TABLE.as_ptr()) };
        vreinterpretq_u64_u8(vqtbl1q_u8(vreinterpretq_u8_u64(veorq_u64(x, y)), table))
    }

```
-/

namespace rind.argon2neon.low.aarch64.argon2

def blamka2_umlal (x0 x1 y0 y1 : BitVec 128) : Result (BitVec 128 × BitVec 128) := do
  let x ← vuzp1q_u32 x0 x1
  let y ← vuzp1q_u32 y0 y1
  let xl ← vget_low_u32 x
  let yl ← vget_low_u32 y
  let lo ← vmull_u32 xl yl
  let hi ← vmull_high_u32 x y
  let a0 ← vaddq_u64 x0 lo
  let b0 ← vaddq_u64 y0 lo
  let a1 ← vaddq_u64 x1 hi
  let b1 ← vaddq_u64 y1 hi
  let a ← vaddq_u64 a0 b0
  let b ← vaddq_u64 a1 b1
  ok (a, b)

def neon.xor_rotr24 (x y : BitVec 128) : Result (BitVec 128) :=
  vqtbl1q_u8 (x ^^^ y) 0x0a09080f0e0d0c0b0201000706050403#128

def neon.xor_rotr16 (x y : BitVec 128) : Result (BitVec 128) :=
  vqtbl1q_u8 (x ^^^ y) 0x09080f0e0d0c0b0a0100070605040302#128

end rind.argon2neon.low.aarch64.argon2

namespace rind.argon2neon.low.aarch64.cpu

-- Quantify over every CPU feature outcome, including the baseline path.
opaque HaveSha3.detected : Option HaveSha3
def HaveSha3.check_fast : Result (Option HaveSha3) := ok HaveSha3.detected

end rind.argon2neon.low.aarch64.cpu
