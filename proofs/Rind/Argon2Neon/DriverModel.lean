module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Neon.Round
public import Rind.Argon2Neon.Scalar
public import Rind.Argon2.BlockSpec
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd

/-!
The raw loads and stores operate on pairs of adjacent little-endian words.
The scalar rider has its own registers and touches no vector state, so its
four steps can be grouped together. The first loop calls contiguous lines
columns, while the RFC calls these rows.

```rust
macro_rules! round {
    ($v:ident) => {
        g1(&mut $v);
        g2(&mut $v);
        diagonalize(&mut $v[0]);
        diagonalize(&mut $v[1]);
        g1(&mut $v);
        g2(&mut $v);
        undiagonalize(&mut $v[0]);
        undiagonalize(&mut $v[1]);
    };
}

macro_rules! round_with_scalar {
    ($v:ident, $s:ident) => {
        g1(&mut $v);
        super::scalar::half(&mut $s, &super::scalar::COLUMNS, 32, 24);
        g2(&mut $v);
        super::scalar::half(&mut $s, &super::scalar::COLUMNS, 16, 63);
        diagonalize(&mut $v[0]);
        diagonalize(&mut $v[1]);
        g1(&mut $v);
        super::scalar::half(&mut $s, &super::scalar::DIAGONALS, 32, 24);
        g2(&mut $v);
        super::scalar::half(&mut $s, &super::scalar::DIAGONALS, 16, 63);
        undiagonalize(&mut $v[0]);
        undiagonalize(&mut $v[1]);
    };
}

macro_rules! fill {
    ($features:literal, $scalar_rider:literal) => {
        use core::arch::aarch64::*;
        use core::mem::MaybeUninit;

        use super::{diagonalize, undiagonalize};
        use crate::low::generic::argon2::{Argon2Block, Argon2Out};

        /// Writes G(`prev`, `reference`) to `out`.
        ///
        /// # Safety
        /// The CPU must have every feature this function enables.
        #[target_feature(enable = $features)]
        #[expect(
            clippy::arithmetic_side_effects,
            clippy::indexing_slicing,
            reason = "the vector loops take even col, row <= 6, j < 2, and k < 8, so every lane index is at most 8 * 7 + 7 = 63; the scalar rider runs only for col, row < 4, with k < 16, so every word index is at most 16 * 7 + 15 = 127"
        )]
        pub(super) unsafe fn compress(
            prev: &Argon2Block,
            reference: &Argon2Block,
            out: Argon2Out<'_>,
        ) {
            // Only an `Xor` block is read, and it holds a whole initialized
            // block.
            let (next, with_xor) = match out {
                Argon2Out::Set(out) => (out.as_mut_ptr().cast::<u64>(), false),
                Argon2Out::Xor(out) => (core::ptr::from_mut(out).cast::<u64>(), true),
            };
            let mut state = [MaybeUninit::<uint64x2_t>::uninit(); 64];
            let mut xy = [MaybeUninit::<uint64x2_t>::uninit(); 64];
            // SAFETY: each block is 1024 bytes, sixty-four 16-byte lanes, and
            // every index below is under 64. The column rounds write each
            // `state` and `xy` lane before the row rounds read it, and read
            // `next` only when xoring, before the row rounds overwrite it.
            unsafe {
                // Two independent vector rounds at a time: one round's G
                // steps form a single dependency chain, which a narrow core
                // waits on. With `$scalar_rider`, rounds 6 and 7 of each pass
                // run in scalar registers beside the first two pairs.
                for col in (0..if $scalar_rider { 6 } else { 8 }).step_by(2) {
                    let mut v = [[vdupq_n_u64(0); 8]; 2];
                    for (j, half) in v.iter_mut().enumerate() {
                        for (k, lane) in half.iter_mut().enumerate() {
                            let i = 8 * (col + j) + k;
                            let r = veorq_u64(
                                vld1q_u64(prev.0.as_ptr().add(2 * i)),
                                vld1q_u64(reference.0.as_ptr().add(2 * i)),
                            );
                            xy[i].write(if with_xor {
                                veorq_u64(r, vld1q_u64(next.add(2 * i)))
                            } else {
                                r
                            });
                            *lane = r;
                        }
                    }
                    if $scalar_rider && col < 4 {
                        // Column 6 + col / 2: words 16 * c onwards.
                        let base = 16 * (6 + col / 2);
                        let mut s = [0u64; 16];
                        for (k, word) in s.iter_mut().enumerate() {
                            let r = *prev.0.get_unchecked(base + k)
                                ^ *reference.0.get_unchecked(base + k);
                            xy.as_mut_ptr().cast::<u64>().add(base + k).write(if with_xor {
                                r ^ next.add(base + k).read()
                            } else {
                                r
                            });
                            *word = r;
                        }
                        round_with_scalar!(v, s);
                        for (k, word) in s.into_iter().enumerate() {
                            state.as_mut_ptr().cast::<u64>().add(base + k).write(word);
                        }
                    } else {
                        round!(v);
                    }
                    for (j, half) in v.into_iter().enumerate() {
                        for (k, lane) in half.into_iter().enumerate() {
                            state[8 * (col + j) + k].write(lane);
                        }
                    }
                }
                for row in (0..if $scalar_rider { 6 } else { 8 }).step_by(2) {
                    let mut v = [[vdupq_n_u64(0); 8]; 2];
                    for (j, half) in v.iter_mut().enumerate() {
                        for (k, lane) in half.iter_mut().enumerate() {
                            *lane = state[row + j + 8 * k].assume_init();
                        }
                    }
                    if $scalar_rider && row < 4 {
                        // Row 6 + row / 2: lanes r, r + 8, ..., two words each.
                        let r = 6 + row / 2;
                        let mut s = [0u64; 16];
                        for (k, word) in s.iter_mut().enumerate() {
                            *word = state.as_mut_ptr().cast::<u64>()
                                .add(2 * (r + 8 * (k / 2)) + k % 2)
                                .read();
                        }
                        round_with_scalar!(v, s);
                        for (k, word) in s.into_iter().enumerate() {
                            let w = 2 * (r + 8 * (k / 2)) + k % 2;
                            next.add(w)
                                .write(word ^ xy.as_mut_ptr().cast::<u64>().add(w).read());
                        }
                    } else {
                        round!(v);
                    }
                    for (j, half) in v.into_iter().enumerate() {
                        for (k, lane) in half.into_iter().enumerate() {
                            let i = row + j + 8 * k;
                            let out = veorq_u64(lane, xy[i].assume_init());
                            vst1q_u64(next.add(2 * i), out);
                        }
                    }
                }
            }
        }

        #[target_feature(enable = $features)]
        fn g1(v: &mut [[uint64x2_t; 8]; 2]) {
            let [
                [a0, a1, b0, b1, c0, c1, d0, d1],
                [e0, e1, f0, f1, g0, g1, h0, h1],
            ] = *v;
            let (a0, a1) = blamka2(a0, a1, b0, b1);
            let (e0, e1) = blamka2(e0, e1, f0, f1);
            let d0 = xor_rotr32(d0, a0);
            let h0 = xor_rotr32(h0, e0);
            let d1 = xor_rotr32(d1, a1);
            let h1 = xor_rotr32(h1, e1);
            let (c0, c1) = blamka2(c0, c1, d0, d1);
            let (g0, g1) = blamka2(g0, g1, h0, h1);
            let b0 = xor_rotr24(b0, c0);
            let f0 = xor_rotr24(f0, g0);
            let b1 = xor_rotr24(b1, c1);
            let f1 = xor_rotr24(f1, g1);
            *v = [
                [a0, a1, b0, b1, c0, c1, d0, d1],
                [e0, e1, f0, f1, g0, g1, h0, h1],
            ];
        }

        #[target_feature(enable = $features)]
        fn g2(v: &mut [[uint64x2_t; 8]; 2]) {
            let [
                [a0, a1, b0, b1, c0, c1, d0, d1],
                [e0, e1, f0, f1, g0, g1, h0, h1],
            ] = *v;
            let (a0, a1) = blamka2(a0, a1, b0, b1);
            let (e0, e1) = blamka2(e0, e1, f0, f1);
            let d0 = xor_rotr16(d0, a0);
            let h0 = xor_rotr16(h0, e0);
            let d1 = xor_rotr16(d1, a1);
            let h1 = xor_rotr16(h1, e1);
            let (c0, c1) = blamka2(c0, c1, d0, d1);
            let (g0, g1) = blamka2(g0, g1, h0, h1);
            let b0 = xor_rotr63(b0, c0);
            let f0 = xor_rotr63(f0, g0);
            let b1 = xor_rotr63(b1, c1);
            let f1 = xor_rotr63(f1, g1);
            *v = [
                [a0, a1, b0, b1, c0, c1, d0, d1],
                [e0, e1, f0, f1, g0, g1, h0, h1],
            ];
        }
    };
}

mod neon {
    use super::blamka2_umull as blamka2;

    fill!("neon", true);

    #[target_feature(enable = "neon")]
    fn xor_rotr32(x: uint64x2_t, y: uint64x2_t) -> uint64x2_t {
        vreinterpretq_u64_u32(vrev64q_u32(vreinterpretq_u32_u64(veorq_u64(x, y))))
    }

    #[target_feature(enable = "neon")]
    fn xor_rotr24(x: uint64x2_t, y: uint64x2_t) -> uint64x2_t {
        const TABLE: [u8; 16] = [3, 4, 5, 6, 7, 0, 1, 2, 11, 12, 13, 14, 15, 8, 9, 10];
        // SAFETY: `TABLE` is 16 bytes.
        let table = unsafe { vld1q_u8(TABLE.as_ptr()) };
        vreinterpretq_u64_u8(vqtbl1q_u8(vreinterpretq_u8_u64(veorq_u64(x, y)), table))
    }

    #[target_feature(enable = "neon")]
    fn xor_rotr16(x: uint64x2_t, y: uint64x2_t) -> uint64x2_t {
        const TABLE: [u8; 16] = [2, 3, 4, 5, 6, 7, 0, 1, 10, 11, 12, 13, 14, 15, 8, 9];
        // SAFETY: `TABLE` is 16 bytes.
        let table = unsafe { vld1q_u8(TABLE.as_ptr()) };
        vreinterpretq_u64_u8(vqtbl1q_u8(vreinterpretq_u8_u64(veorq_u64(x, y)), table))
    }

    #[target_feature(enable = "neon")]
    fn xor_rotr63(x: uint64x2_t, y: uint64x2_t) -> uint64x2_t {
        let z = veorq_u64(x, y);
        veorq_u64(vshrq_n_u64::<63>(z), vaddq_u64(z, z))
    }
}

mod sha3 {
    use super::blamka2_umlal as blamka2;

    fill!("neon,sha3", false);

    #[target_feature(enable = "neon,sha3")]
    fn xor_rotr32(x: uint64x2_t, y: uint64x2_t) -> uint64x2_t {
        vxarq_u64::<32>(x, y)
    }

    #[target_feature(enable = "neon,sha3")]
    fn xor_rotr24(x: uint64x2_t, y: uint64x2_t) -> uint64x2_t {
        vxarq_u64::<24>(x, y)
    }

    #[target_feature(enable = "neon,sha3")]
    fn xor_rotr16(x: uint64x2_t, y: uint64x2_t) -> uint64x2_t {
        vxarq_u64::<16>(x, y)
    }

    #[target_feature(enable = "neon,sha3")]
    fn xor_rotr63(x: uint64x2_t, y: uint64x2_t) -> uint64x2_t {
        vxarq_u64::<63>(x, y)
    }
}

```
-/

namespace Rind.Argon2.Neon
open rind.argon2 rind.argon2.low.generic.argon2

def unpack (v : Registers) : State :=
  Std.Array.make 16#usize (List.ofFn fun i : Fin 16 =>
    ⟨lane64 v.val[i.val / 2]! (i.val % 2)⟩)

abbrev Lines := Std.Array State 8#usize

/-- The vector pairs start at lines 0, 2 and 4. Plain NEON interleaves
lines 6 and 7 with the first two pairs. SHA3 takes one more pair. -/
def run (fill : Fill) (read : Nat → State) : Result Lines := do
  let two := fun i => round fill (batch (read i) (read (i + 1)))
  let a ← two 0
  let b ← two 2
  let c ← two 4
  let (x, y) ← match fill with
    | .neon => do
      let x ← rider (read 6)
      let y ← rider (read 7)
      ok (x, y)
    | .sha3 => do
      let d ← two 6
      ok (unpack d.val[0]!, unpack d.val[1]!)
  ok (Std.Array.make 8#usize
    [unpack a.val[0]!, unpack a.val[1]!, unpack b.val[0]!, unpack b.val[1]!,
     unpack c.val[0]!, unpack c.val[1]!, x, y])

def contiguous (b : Argon2Block) (i : Nat) : State :=
  Std.Array.make 16#usize (List.ofFn fun k : Fin 16 =>
    b.val[2 * (8 * i + k.val / 2) + k.val % 2]!)

def strided (b : Argon2Block) (i : Nat) : State :=
  Std.Array.make 16#usize (List.ofFn fun k : Fin 16 =>
    b.val[2 * (i + 8 * (k.val / 2)) + k.val % 2]!)

def writeContiguous (lines : Lines) : Argon2Block :=
  Std.Array.make 128#usize (List.ofFn fun i : Fin 128 =>
    lines.val[i.val / 16]!.val[i.val % 16]!) (by rw [List.length_ofFn]; rfl)

def writeStrided (lines : Lines) : Argon2Block :=
  Std.Array.make 128#usize (List.ofFn fun i : Fin 128 =>
    lines.val[i.val / 2 % 8]!.val[2 * (i.val / 16) + i.val % 2]!) (by rw [List.length_ofFn]; rfl)

def compress (fill : Fill) (x y : Argon2Block) (out : Option Argon2Block) : Result Argon2Block := do
  let r := low.argon2Xor x y
  let xy := match out with
    | none => r
    | some old => low.argon2Xor r old
  let first ← run fill (contiguous r)
  let second ← run fill (strided (writeContiguous first))
  ok (low.argon2Xor (writeStrided second) xy)

end Rind.Argon2.Neon
