// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! SHA-1's block function, FIPS 180-4 section 6.1.2, which the portable
//! backend runs and the x86_64 and armv7 tests check their assembly against.
//!
//! `proofs/Rind/Portable/Sha1Compress.lean` proves it computes FIPS 180-4's
//! compression of each block in turn. So that Aeneas can translate it, it
//! indexes rather than iterating chunks, loops with `while` rather than
//! `step_by`, and its round and schedule step are functions, inlined into the
//! same code the macros alone gave.

// Ch, Parity, and Maj, FIPS 180-4 section 4.1.1, in the forms aws-lc's C uses.
#[inline(always)]
fn ch(x: u32, y: u32, z: u32) -> u32 {
    z ^ (x & (y ^ z))
}

#[inline(always)]
fn parity(x: u32, y: u32, z: u32) -> u32 {
    x ^ y ^ z
}

#[inline(always)]
fn maj(x: u32, y: u32, z: u32) -> u32 {
    (x & y) | (z & (x | y))
}

/// One round's new `e`, given its function of `b`, `c`, and `d`, `f`, its
/// constant `k`, and its schedule word `w`. The round also rotates `b`, which
/// the caller does, and renames the rest.
#[inline(always)]
fn round(a: u32, e: u32, f: u32, k: u32, w: u32) -> u32 {
    e.wrapping_add(a.rotate_left(5))
        .wrapping_add(f)
        .wrapping_add(k)
        .wrapping_add(w)
}

/// The schedule word for round `t`, from a 16-word window `w` of the
/// schedule: rounds below 16 read the block's words, and each later one
/// writes W[t] = ROTL1(W[t - 3] ^ W[t - 8] ^ W[t - 14] ^ W[t - 16]) over
/// W[t - 16], with each index taken mod 16 in the window.
#[inline(always)]
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "every index is taken mod 16 into the 16-word window, and t < 80"
)]
fn word(w: &mut [u32; 16], t: usize) -> u32 {
    if t >= 16 {
        w[t % 16] =
            (w[(t + 13) % 16] ^ w[(t + 8) % 16] ^ w[(t + 2) % 16] ^ w[t % 16]).rotate_left(1);
    }
    w[t % 16]
}

/// Compresses whole 64-byte `blocks` into `state`.
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "blocks.len() is a multiple of 64, asserted, so off + 64 <= blocks.len() while off < blocks.len(); j < 16 gives 4 * j + 3 < 64; t + 4 < 80"
)]
pub(crate) fn sha1_compress_blocks(state: &mut [u32; 5], blocks: &[u8]) {
    assert!(blocks.len().is_multiple_of(64));
    let mut off = 0;
    while off < blocks.len() {
        let block = &blocks[off..off + 64];
        let mut w = [0u32; 16];
        for j in 0..16 {
            w[j] = u32::from_be_bytes([
                block[4 * j],
                block[4 * j + 1],
                block[4 * j + 2],
                block[4 * j + 3],
            ]);
        }

        let mut a = state[0];
        let mut b = state[1];
        let mut c = state[2];
        let mut d = state[3];
        let mut e = state[4];
        let mut t = 0;

        // Five rounds from `t`.  Rather than shifting a..e along after every
        // round, each round renames them, so the names line up again after
        // five.
        macro_rules! rounds5 {
            ($f:ident, $k:literal) => {
                e = round(a, e, $f(b, c, d), $k, word(&mut w, t));
                b = b.rotate_left(30);
                d = round(e, d, $f(a, b, c), $k, word(&mut w, t + 1));
                a = a.rotate_left(30);
                c = round(d, c, $f(e, a, b), $k, word(&mut w, t + 2));
                e = e.rotate_left(30);
                b = round(c, b, $f(d, e, a), $k, word(&mut w, t + 3));
                d = d.rotate_left(30);
                a = round(b, a, $f(c, d, e), $k, word(&mut w, t + 4));
                c = c.rotate_left(30);
                t += 5;
            };
        }

        while t < 20 {
            rounds5!(ch, 0x5a827999);
        }
        while t < 40 {
            rounds5!(parity, 0x6ed9eba1);
        }
        while t < 60 {
            rounds5!(maj, 0x8f1bbcdc);
        }
        while t < 80 {
            rounds5!(parity, 0xca62c1d6);
        }

        state[0] = state[0].wrapping_add(a);
        state[1] = state[1].wrapping_add(b);
        state[2] = state[2].wrapping_add(c);
        state[3] = state[3].wrapping_add(d);
        state[4] = state[4].wrapping_add(e);
        off += 64;
    }
}
