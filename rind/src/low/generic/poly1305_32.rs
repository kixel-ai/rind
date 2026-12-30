// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Poly1305 in five 26-bit limbs held in `u32`s, for `aead::Sealer` and
//! associated data in more than one part on 32-bit targets without NEON, and
//! for the portable backend where build.rs selects it (`rind_poly1305_32`).
//! Each limb product is one 32x32->64-bit multiply, which a 32-bit core does
//! in one or two instructions, where HACL*'s 26-bit limbs, which
//! `portable::mac_poly1305` keeps in `u64`s, take 64-bit multiplies and adds a
//! 32-bit compiler cannot always narrow.
//!
//! The radix and the carry chain are Andrew Moon's poly1305-donna-32 (public
//! domain or MIT). proofs/Rind/Mcu/Poly1305Stream.lean proves this code against
//! RFC 8439, with whole limb products rather than `rind_mul16`'s halves.
//! Tests cover every carry out of the final reduction, and agreement with
//! HACL*'s verified Poly1305 and Graviola's 64-bit one over random keys,
//! messages and splits.
//!
//! It adds, multiplies, shifts and masks, and branches on no secret: the final
//! choice between `h` and `h - p` is a mask. Its time depends on no secret on
//! a core whose 32x32->64-bit multiply takes the same time for every operand
//! and whose compiler adds two `u64`s without a branch on the carry, which
//! esp LLVM's Xtensa does not, so rind refuses it (docs/platforms.md). Where
//! that multiply ends early, is missing, or is a library call, `rind_mul16`
//! (see build.rs) builds each limb product from 16-bit halves
//! (`generic::mul16`): a 32-bit `mul` on the Cortex-M0, the same `mul` with bit
//! 31 set on ARMv4T and ARMv5TE so the early-out takes its long path.
//! Those cores keep HACL*'s until a board times this one faster there, so
//! only `admin/ct-vartime` builds that path today. MIPS and 32-bit PowerPC
//! are not in that list: this widening multiply is what they would run, and
//! it can finish early (docs/platforms.md).

use super::blockwise::Blockwise;
use super::hide::hide;
use crate::low::{Zeroable, ct, zeroise_value};

/// The low 26 bits.
const MASK: u32 = 0x3ff_ffff;

pub(crate) struct Poly1305 {
    /// The accumulator, 130 bits and a few more in five 26-bit limbs, least
    /// significant first.
    h: [u32; 5],

    /// The clamped first half of the key, in five 26-bit limbs.
    r: [u32; 5],

    /// The second half of the key, added to the result, in four 32-bit words.
    s: [u32; 4],

    /// Unprocessed input.
    bw: Blockwise<16>,
}

impl Poly1305 {
    pub(crate) fn new(key: &[u8; 32]) -> Self {
        let mut r = [0u8; 16];
        r.copy_from_slice(&key[..16]);
        let mut s = [0u8; 16];
        s.copy_from_slice(&key[16..]);
        // Clamp r by ANDing it with 0x0ffffffc0ffffffc0ffffffc0fffffff (RFC
        // 8439 section 2.5.1), limb by limb: so r[0], r[1], r[2] and r[3]
        // < 2^26, and r[4] < 2^20.
        let [r0, r1, r2, r3, r4] = limbs(le_words(r));
        let r = [
            r0 & 0x3ff_ffff,
            r1 & 0x3ff_ff03,
            r2 & 0x3ff_c0ff,
            r3 & 0x3f0_3fff,
            r4 & 0x00f_ffff,
        ];
        Self {
            h: [0; 5],
            r,
            s: le_words(s),
            bw: Blockwise::new(),
        }
    }

    pub(crate) fn add_bytes(&mut self, bytes: &[u8]) {
        let bytes = self.bw.add_leading(bytes);

        if let Some(block) = self.bw.take() {
            self.blocks(&[block], 1 << 24);
        }

        let (full_blocks, remainder) = bytes.as_chunks::<16>();
        self.blocks(full_blocks, 1 << 24);

        self.bw.add_trailing(remainder);
    }

    /// The tag: the padded last block, then `tag`.
    #[inline(never)]
    #[expect(
        clippy::indexing_slicing,
        reason = "Blockwise<16> leaves fewer than 16 bytes, so tail.len() < 16"
    )]
    pub(crate) fn finish(mut self) -> [u8; 16] {
        // The short last block's 1 goes after its bytes, not at bit 128.
        if let Some(tail) = self.bw.peek_remaining() {
            let mut block = [0u8; 16];
            block[..tail.len()].copy_from_slice(tail);
            block[tail.len()] = 0x01;
            self.blocks(&[block], 0);
        }
        tag(&self.h, &self.s)
    }

    /// h = (h + block) * r for each block, where `hibit` is 2^24 in the top
    /// limb, the 2^128 RFC 8439 sets above a whole block, or 0 for a padded
    /// last block, which carries its own 1.
    ///
    /// Never inlined, so `admin/ct-vartime` finds it by name, as it finds
    /// `finish`, and checks that with `rind_mul16` it holds no variable-time
    /// multiply. It runs once per update, over every block of it.
    #[inline(never)]
    fn blocks(&mut self, blocks: &[[u8; 16]], hibit: u32) {
        let mut st = Blocks::new(self, hibit);
        for b in blocks {
            st.block(le_words(*b));
        }
        self.h = st.h;
    }
}

/// `Poly1305::blocks`' working state, kept in registers across its loop.
struct Blocks {
    h: [u32; 5],
    r: [u32; 5],
    /// 5 * r[1..], for the products at or above 2^130.
    s: [u32; 4],
    hibit: u32,
}

impl Blocks {
    #[inline(always)]
    fn new(p: &Poly1305, hibit: u32) -> Self {
        let [_, r1, r2, r3, r4] = p.r;
        // 2^130 = 5 (mod p), so a product's part at or above 2^130 folds
        // back in multiplied by 5: s1..s4 < 5 * 2^26 < 2^29.
        Self {
            h: p.h,
            r: p.r,
            s: [times5(r1), times5(r2), times5(r3), times5(r4)],
            hibit,
        }
    }

    /// h = (h + m) * r for the block `m`, as four little-endian words.
    #[inline(always)]
    fn block(&mut self, m: [u32; 4]) {
        let [mut h0, mut h1, mut h2, mut h3, mut h4] = self.h;

        // On entry, h0, h2, h3 and h4 < 2^26 and h1 < 2^26 + 2^6 (from
        // the last block's carries, or 0), and each limb of the block is
        // under 2^26, or 2^25 for the top one, so each sum is under 2^27
        // but h1, which is under 2^27 + 2^6.
        // A debug build's overflow checks would branch on the secret, as
        // these assertions would without declassifying, hence wrapping
        // arithmetic, here and below.
        let [m0, m1, m2, m3, m4] = limbs(m);
        h0 = h0.wrapping_add(m0);
        h1 = h1.wrapping_add(m1);
        h2 = h2.wrapping_add(m2);
        h3 = h3.wrapping_add(m3);
        h4 = h4.wrapping_add(m4 | self.hibit);
        debug_assert!(ct::into_public(h0 | h2 | h3 | h4) < 1 << 27);
        debug_assert!(ct::into_public(h1) < (1 << 27) + (1 << 6));

        // The product, folded and carried; see `reduce`.
        [h0, h1, h2, h3, h4] = reduce([h0, h1, h2, h3, h4], self.r, self.s);

        self.h = [h0, h1, h2, h3, h4];
    }
}

/// `h` fully reduced mod p, plus `s` mod 2^128, as the tag's bytes. Apart
/// from `finish`, whose only branch is on the public length of the last
/// block, and never inlined, so `admin/ct-vartime` finds it by name: it holds
/// no branch at all, and its only product is five times a carry, not a
/// widening multiply.
#[inline(never)]
fn tag(h: &[u32; 5], s: &[u32; 4]) -> [u8; 16] {
    let [mut h0, mut h1, mut h2, mut h3, mut h4] = *h;

    // Carry fully: each limb below 2^26, and h4's carry folded into h0
    // as 5, since 2^130 = 5 (mod p), as poly1305-donna-32 does. One pass
    // is enough. `blocks` leaves h0, h2, h3 and h4 under 2^26 and h1
    // under 2^26 + 2^6, so h1's carry is 0 or 1, and h4 carries only if
    // h1 did, leaving h1 under 2^6. h0 then exceeds 2^26 - 1 only by
    // that carry's 5, so its carry is 0 or 1, and 1 only when h1 is
    // under 2^6, so adding it leaves h1 under 2^26. `finish_carries_far`
    // takes every carry here.
    let mut c;
    c = h1 >> 26;
    h1 &= MASK;
    h2 = h2.wrapping_add(c);
    c = h2 >> 26;
    h2 &= MASK;
    h3 = h3.wrapping_add(c);
    c = h3 >> 26;
    h3 &= MASK;
    h4 = h4.wrapping_add(c);
    c = h4 >> 26;
    h4 &= MASK;
    h0 = h0.wrapping_add(times5(c));
    c = h0 >> 26;
    h0 &= MASK;
    h1 = h1.wrapping_add(c);
    debug_assert!(ct::into_public(h0 | h1 | h2 | h3 | h4) < 1 << 26);

    // g = h + 5 - 2^130, which is h - p, and is not negative exactly
    // when h >= p. Its sign is the top bit of g4, so the mask picks g
    // then and h otherwise. `hide` keeps the compiler from turning that
    // select into a branch on h, which RISC-V, with no cmov, would emit.
    let mut g0 = h0.wrapping_add(5);
    c = g0 >> 26;
    g0 &= MASK;
    let mut g1 = h1.wrapping_add(c);
    c = g1 >> 26;
    g1 &= MASK;
    let mut g2 = h2.wrapping_add(c);
    c = g2 >> 26;
    g2 &= MASK;
    let mut g3 = h3.wrapping_add(c);
    c = g3 >> 26;
    g3 &= MASK;
    let g4 = h4.wrapping_add(c).wrapping_sub(1 << 26);

    let use_g = hide((g4 >> 31).wrapping_sub(1));
    let use_h = !use_g;
    h0 = (h0 & use_h) | (g0 & use_g);
    h1 = (h1 & use_h) | (g1 & use_g);
    h2 = (h2 & use_h) | (g2 & use_g);
    h3 = (h3 & use_h) | (g3 & use_g);
    h4 = (h4 & use_h) | (g4 & use_g);

    // Repack the low 128 bits into 32-bit words, and add s mod 2^128.
    let words = [
        h0 | (h1 << 26),
        (h1 >> 6) | (h2 << 20),
        (h2 >> 12) | (h3 << 14),
        (h3 >> 18) | (h4 << 8),
    ];
    add_s(words, *s)
}

/// `words` plus `s` mod 2^128, as the tag's bytes.
#[inline(always)]
fn add_s([w0, w1, w2, w3]: [u32; 4], [s0, s1, s2, s3]: [u32; 4]) -> [u8; 16] {
    // Written out for each word, since Aeneas cannot translate a loop over
    // zipped iterators.
    let ([t0, t1, t2, t3], c) = add(w0, s0, 0);
    let ([t4, t5, t6, t7], c) = add(w1, s1, c);
    let ([t8, t9, t10, t11], c) = add(w2, s2, c);
    let ([t12, t13, t14, t15], _) = add(w3, s3, c);
    [
        t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15,
    ]
}

/// `word + s + carry` mod 2^32, as bytes, and its carry out.
#[inline(always)]
fn add(word: u32, s: u32, carry: u32) -> ([u8; 4], u32) {
    let sum = u64::from(word)
        .wrapping_add(u64::from(s))
        .wrapping_add(u64::from(carry));
    ((sum as u32).to_le_bytes(), (sum >> 32) as u32)
}

/// h * r partially reduced: the limbs of `h` times `r`, with the products at
/// or above 2^130 folded back through `s` = 5 * r[1..], then carried so each
/// limb is under 2^26 but the second, which is under 2^26 + 2^6. The five
/// products of a limb sum in a `u64`.
#[inline(always)]
fn reduce(
    [mut h0, mut h1, mut h2, mut h3, mut h4]: [u32; 5],
    r: [u32; 5],
    s: [u32; 4],
) -> [u32; 5] {
    let [r0, r1, r2, r3, r4] = r;
    let [s1, s2, s3, s4] = s;
    // Schoolbook multiplication, with the products at or above 2^130
    // folded back through s. Each product is under
    // (2^27 + 2^6) * 5 * 2^26, so each sum of five is under 2^58. Each is
    // `mul`, four 16-bit halves under `rind_mul16`.
    let h = [h0, h1, h2, h3, h4];
    let d0 = dot(h, [r0, s4, s3, s2, s1]);
    let d1 = dot(h, [r1, r0, s4, s3, s2]);
    let d2 = dot(h, [r2, r1, r0, s4, s3]);
    let d3 = dot(h, [r3, r2, r1, r0, s4]);
    let d4 = dot(h, [r4, r3, r2, r1, r0]);

    // Partially reduce: carry each limb into the next. Each carry is
    // the sum shifted down 26 bits, plus the carry before, so under
    // 2^32. d4 holds no product with s, so with d3's carry it is under
    // 2^27 * (2^20 + 4 * 2^26) + 2^32, its carry under 2^29 + 2^22, and
    // h0, under 2^26, plus 5 times that carry is under 2^32.
    let mut c;
    c = (d0 >> 26) as u32;
    h0 = d0 as u32 & MASK;
    let d1 = d1.wrapping_add(u64::from(c));
    c = (d1 >> 26) as u32;
    h1 = d1 as u32 & MASK;
    let d2 = d2.wrapping_add(u64::from(c));
    c = (d2 >> 26) as u32;
    h2 = d2 as u32 & MASK;
    let d3 = d3.wrapping_add(u64::from(c));
    c = (d3 >> 26) as u32;
    h3 = d3 as u32 & MASK;
    let d4 = d4.wrapping_add(u64::from(c));
    c = (d4 >> 26) as u32;
    h4 = d4 as u32 & MASK;
    h0 = h0.wrapping_add(times5(c));
    c = h0 >> 26;
    h0 &= MASK;
    h1 = h1.wrapping_add(c);
    [h0, h1, h2, h3, h4]
}

/// The sum of the 64-bit products of `a`'s and `b`'s limbs, pairwise, each
/// one [`mul`].
#[inline(always)]
fn dot(a: [u32; 5], b: [u32; 5]) -> u64 {
    mul(a[0], b[0])
        .wrapping_add(mul(a[1], b[1]))
        .wrapping_add(mul(a[2], b[2]))
        .wrapping_add(mul(a[3], b[3]))
        .wrapping_add(mul(a[4], b[4]))
}

/// The 64-bit product of two 32-bit limbs: one `umull` on a
/// Cortex-M4 or 32-bit ARM application core.
///
/// On `powerpc-unknown-linux-gnu` this lowers to `mulhwu` and `mullw`, and a
/// 16-bit half lowers to `mullw` after the top half is cleared. `rind_mul16`
/// is not set there: that `mullw` is the instruction that finishes early, and
/// a sequence that holds the early exit off was not checked. 32-bit `mips`
/// is the same choice. Rust 1.98.1 ships no prebuilt MIPS standard library,
/// so that codegen was not checked. See docs/platforms.md.
#[cfg(not(rind_mul16))]
#[inline(always)]
fn mul(a: u32, b: u32) -> u64 {
    u64::from(a).wrapping_mul(u64::from(b))
}

// Where the 32x32->64-bit multiply ends early, is missing, or is a library
// call, four 16-bit halves.
#[cfg(rind_mul16)]
use super::mul16::mul16 as mul;

/// `5 * x`. A core whose 32-bit `mul` takes the same time for every operand
/// keeps that multiply. Where it ends early, two hidden adds stand in, and
/// the two barriers are separate so the compiler cannot turn them back into
/// `mul`.
#[inline(always)]
fn times5(x: u32) -> u32 {
    #[cfg(rind_mul16_top)]
    {
        let y = hide(x);
        y.wrapping_add(hide(x << 2))
    }
    #[cfg(not(rind_mul16_top))]
    {
        x.wrapping_mul(5)
    }
}

/// 16 bytes as four little-endian words.
#[inline(always)]
fn le_words(bytes: [u8; 16]) -> [u32; 4] {
    let [
        b0,
        b1,
        b2,
        b3,
        b4,
        b5,
        b6,
        b7,
        b8,
        b9,
        b10,
        b11,
        b12,
        b13,
        b14,
        b15,
    ] = bytes;
    [
        u32::from_le_bytes([b0, b1, b2, b3]),
        u32::from_le_bytes([b4, b5, b6, b7]),
        u32::from_le_bytes([b8, b9, b10, b11]),
        u32::from_le_bytes([b12, b13, b14, b15]),
    ]
}

/// 128 bits, as four little-endian words, in five 26-bit limbs, the top one
/// 24 bits.
#[inline(always)]
fn limbs([w0, w1, w2, w3]: [u32; 4]) -> [u32; 5] {
    [
        w0 & MASK,
        ((w0 >> 26) | (w1 << 6)) & MASK,
        ((w1 >> 20) | (w2 << 12)) & MASK,
        ((w2 >> 14) | (w3 << 18)) & MASK,
        w3 >> 8,
    ]
}

impl Drop for Poly1305 {
    fn drop(&mut self) {
        // The clamped `r` and the pad `s` are the key, `h` is a function of
        // it and the message, and `bw` holds message bytes: one wipe of the
        // whole value, as AGENTS.md has a key type do.
        zeroise_value(self);
    }
}

// SAFETY: integers only.
unsafe impl Zeroable for Poly1305 {}

// The aligned word load no target runs: `Rind.Mcu.WordCast` models it, and
// `admin/spec-tests` compares the two. Its `unsafe` lives apart, as this file's
// `debug_assert!`s keep it from sharing a file with any
// (`low::tests::no_debug_assert_beside_unsafe`).
#[cfg(test)]
#[path = "poly1305_32_words.rs"]
mod words;

// Apart from `tests`, which has no `unsafe`: this file's `debug_assert!`s keep
// it from sharing a file with any (`low::tests::no_debug_assert_beside_unsafe`).
#[cfg(test)]
#[path = "poly1305_32_zeroing.rs"]
mod zeroing;

#[cfg(test)]
mod tests {
    use super::*;
    #[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
    use crate::low::portable::poly1305::Hacl;

    // Blocks that leave the accumulator as [2^26 - 5, 2^26, 2^26 - 1,
    // 2^26 - 1, 2^26 - 1] before `finish`, 2^130 + 2^26 - 5, so `finish`
    // carries out of every limb, folds h4's carry into h0 as 5, and carries
    // out of h0 into h1, and as [4, 2^26, 2^26 - 1, 2^26 - 1, 2^26 - 1],
    // whose fold carries no further. No other test takes the carry out of
    // h0. Each tag is (h mod p + s) mod 2^128, which Python's integers
    // computed, with s zero and all ones, so adding s carries through every
    // word too.
    #[test]
    fn finish_carries_far() {
        const M: u32 = MASK;
        let cases: [(&str, &str, [u32; 5], &str, &str); 2] = [
            (
                "00000008fcff0f000000000000000000",
                "24fcb28d4e41852590bd93a959856f84",
                [M - 4, M + 1, M, M, M],
                "00000004000000000000000000000000",
                "ffffff03000000000000000000000000",
            ),
            (
                "00000004000000000000000000000000",
                "feffffffffffffffffffcccc8c999999ffffffffffffffffffffffffff000000",
                [4, M + 1, M, M, M],
                "09000000000000000000000000000000",
                "08000000000000000000000000000000",
            ),
        ];
        for (r, msg, h, with_zero, with_ones) in cases {
            for (s, tag) in [("00", with_zero), ("ff", with_ones)] {
                let mut key = [0u8; 32];
                hex_into(r, &mut key[..16]);
                key[16..].fill(u8::from_str_radix(s, 16).unwrap());
                let msg = hex(msg);
                let mut p = Poly1305::new(&key);
                p.add_bytes(&msg);
                assert_eq!(p.h, h, "{r}");
                assert_eq!(p.finish(), hex16(tag), "{r} {s}");

                let mut generic = crate::low::generic::poly1305::Poly1305::new(&key);
                generic.add_bytes(&msg);
                assert_eq!(generic.finish(), hex16(tag), "generic {r} {s}");
                #[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
                {
                    let mut hacl = Hacl::new(&key);
                    hacl.add_bytes(&msg);
                    assert_eq!(hacl.finish(), hex16(tag), "HACL* {r} {s}");
                }
            }
        }
    }

    // Against Graviola's 64-bit Poly1305 and, where the portable backend
    // builds, HACL*'s verified one, which 32-bit targets ran before:
    // random keys and messages of random lengths up to 16 KiB, fed in
    // random pieces, plus every length up to 300 bytes and keys and
    // messages of all ones, which push the accumulator to its largest
    // values before the final reduction, and of all zeros. The key and
    // message are secret, so under `admin/ctgrind` this also checks this
    // Poly1305 is constant time in both.
    #[test]
    fn matches_hacl_and_generic() {
        let mut rng = Rng(0x1305_5eed_0f90_1730);
        let mut cases: Vec<([u8; 32], Vec<u8>)> = Vec::new();
        for (key, byte) in [([0xff; 32], 0xff), ([0; 32], 0)] {
            cases.push((key, vec![byte; 16 * 1024 + 15]));
        }
        let long: Vec<u8> = (0..300).map(|_| rng.next() as u8).collect();
        for len in 0..=long.len() {
            cases.push((key(&mut rng), long[..len].to_vec()));
        }
        let seeds = if cfg!(debug_assertions) { 96 } else { 512 };
        for _ in 0..seeds {
            let len = rng.below(16 * 1024 + 1);
            let msg: Vec<u8> = (0..len).map(|_| rng.next() as u8).collect();
            cases.push((key(&mut rng), msg));
        }

        for (i, (mut key, msg)) in cases.into_iter().enumerate() {
            // At `i % 4` bytes past a word, so `blocks` loads at every alignment.
            let mut buf = vec![0u8; msg.len() + 8];
            let start = buf.as_ptr().addr().wrapping_neg() % 4 + i % 4;
            let at = &mut buf[start..start + msg.len()];
            at.copy_from_slice(&msg);
            ct::secret_slice(&mut key);
            ct::secret_slice(at);
            let (key, msg) = (&key, &*at);
            // The 64-bit-limb Poly1305 ships only on 64-bit targets. A 32-bit
            // one, such as PowerPC, builds its `u64` carries from compares
            // and branches, so there it reads public copies.
            let want = {
                let (mut key, mut msg) = (*key, msg.to_vec());
                if cfg!(target_pointer_width = "32") {
                    ct::public_slice(&mut key);
                    ct::public_slice(&mut msg);
                }
                let mut want = crate::low::generic::poly1305::Poly1305::new(&key);
                want.add_bytes(&msg);
                ct::into_public(want.finish())
            };

            // HACL*'s builds only where the portable backend's dependencies
            // do.
            #[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
            {
                let mut hacl = Hacl::new(key);
                hacl.add_bytes(msg);
                assert_eq!(ct::into_public(hacl.finish()), want, "HACL*");
            }

            // Whole, then in random pieces, some of them empty.
            let mut got = Poly1305::new(key);
            got.add_bytes(msg);
            assert_eq!(ct::into_public(got.finish()), want, "{} bytes", msg.len());
            let mut got = Poly1305::new(key);
            let mut rest = msg;
            while !rest.is_empty() {
                let (piece, tail) = rest.split_at(rng.below(rest.len().min(70) + 1));
                got.add_bytes(piece);
                rest = tail;
            }
            assert_eq!(
                ct::into_public(got.finish()),
                want,
                "{} bytes in pieces",
                msg.len()
            );
        }
    }

    // `add_s` against a `u128` sum: edges (all ones, carry through every
    // word) and random words.
    #[test]
    fn add_s_matches_u128() {
        let check = |w: [u32; 4], s: [u32; 4]| {
            let join = |w: [u32; 4]| w.iter().rev().fold(0, |n, &w| n << 32 | u128::from(w));
            let want = join(w).wrapping_add(join(s)).to_le_bytes();
            assert_eq!(add_s(w, s), want, "{w:x?} {s:x?}");
        };
        let edges = [0, 1, 0xffff, 0x1_0000, 0x7fff_ffff, 0x8000_0000, u32::MAX];
        for a in edges {
            for b in edges {
                check([a, b, a, b], [b, a, b, a]);
                check([u32::MAX; 4], [a, b, a, b]);
            }
        }
        let mut rng = Rng(0x1305_5eed_f00d_cafe);
        for _ in 0..20_000 {
            check(
                [(); 4].map(|()| rng.next() as u32),
                [(); 4].map(|()| rng.next() as u32),
            );
        }
    }

    // The aligned load reads the words `le_words` does, and only whole ones
    // that start on a word.
    #[test]
    fn aligned_words_match_le_words() {
        let words: [u32; 5] = core::array::from_fn(|i| 0x0102_0304 * (i as u32 + 1));
        let bytes = words.map(u32::to_ne_bytes);
        let mut buffer = [0u8; 23];
        let start = buffer.as_ptr().align_offset(4);
        let buffer = &mut buffer[start..][..20];
        buffer.copy_from_slice(bytes.as_flattened());
        let block: [u8; 16] = buffer[..16].try_into().unwrap();
        let loaded = words::aligned(&buffer[..16]).unwrap();
        assert_eq!(
            loaded.iter().map(|w| u32::from_le(*w)).collect::<Vec<_>>(),
            le_words(block)
        );
        assert_eq!(words::aligned(&buffer[1..17]), None);
        assert_eq!(words::aligned(&buffer[..15]), None);
    }

    use super::super::splitmix::Rng;

    fn key(rng: &mut Rng) -> [u8; 32] {
        core::array::from_fn(|_| rng.next() as u8)
    }

    fn hex(s: &str) -> Vec<u8> {
        hex::decode(s).unwrap()
    }

    fn hex_into(s: &str, out: &mut [u8]) {
        out.copy_from_slice(&hex(s));
    }

    fn hex16(s: &str) -> [u8; 16] {
        hex(s).try_into().unwrap()
    }

    // This Poly1305 and HACL*'s, which the 32-bit targets ship, whole and
    // in pieces, on a key and message of all ones in the extreme run.
    #[cfg(rind_backend = "portable")]
    #[test]
    #[ignore = "admin/ct-qemu runs it under qemu"]
    fn ct_qemu_poly1305_32() {
        use crate::low::ct_qemu;

        let secret: [u8; 182] = ct_qemu::bytes();
        let (key, message) = secret.split_first_chunk().unwrap();
        ct_qemu::traced(|| {
            for piece in [150, 7] {
                let (mut ours, mut hacl) = (Poly1305::new(key), Hacl::new(key));
                for piece in message.chunks(piece) {
                    ours.add_bytes(piece);
                    hacl.add_bytes(piece);
                }
                core::hint::black_box((ours.finish(), hacl.finish()));
            }
        });
    }
}
