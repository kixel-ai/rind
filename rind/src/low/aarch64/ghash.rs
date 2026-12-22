// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! GHASH on PMULL, and on aws-lc's NEON code for CPUs without it. Short
//! AES-GCM hashes with intrinsics, based on low/x86_64/ghash.rs.

use core::arch::aarch64::*;
use core::mem;

use super::aes_gcm_vg::LazyVgKey;
use super::cpu::{HaveCryptoExt, HaveSha3};
use super::ghash_neon_armv8::NeonTable;
use super::ghash_pmull;
use crate::low;

#[derive(Clone)]
pub(crate) enum GhashTable {
    Pmull(PmullTable),
    /// NEON's, which the table picks when the CPU lacks the crypto extension.
    Neon(NeonTable),
}

impl GhashTable {
    pub(crate) fn new(h: u128) -> Self {
        match HaveCryptoExt::check() {
            Some(token) => Self::Pmull(PmullTable::new(h, token)),
            None => Self::Neon(NeonTable::new(&h.to_be_bytes())),
        }
    }
}

/// Powers of a GHASH key for PMULL, which only a `HaveCryptoExt` token builds.
#[derive(Clone)]
#[repr(C, align(16))]
pub(crate) struct PmullTable {
    /// H to H^8 in the layout `gcm_init_v8` writes, which s2n-bignum's
    /// AES-GCM kernels read and `mul!` multiplies by: H, m(H, H^2), H^2,
    /// H^3, m(H^3, H^4), H^4, and so on to H^8, with each power's 64-bit
    /// halves swapped and m(A, B) holding the Karatsuba middle terms of A and
    /// B in its low and high halves. The four-way kernels read only the first
    /// six entries.
    pub(crate) htable: [[u64; 2]; 12],
    /// Whether AES-GCM runs the eight-way kernels, which need SHA3's `EOR3`.
    pub(crate) eight_way: Option<HaveSha3>,
    /// pyca/verified-garbage's AES-GCM key context, made on first use, for the
    /// AES-192 messages it is faster at, which only a core without the
    /// eight-way kernels runs it for. Not an `Option`: the table would then
    /// grow a vector's width.
    pub(crate) vg: LazyVgKey,
}

impl PmullTable {
    pub(crate) fn new(h: u128, token: HaveCryptoExt) -> Self {
        let mut htable = [[0; 2]; 12];
        // SAFETY: the token proves the CPU has PMULL.
        unsafe { ghash_pmull::init_asm(&mut htable, &h.to_be_bytes()) };
        let eight_way = HaveSha3::check();
        Self {
            htable,
            eight_way,
            vg: LazyVgKey::new(token),
        }
    }

    /// Folds whole blocks of `input` into the GHASH state `xi`, held in the
    /// byte order of a block.
    fn ghash(&self, xi: &mut [u8; 16], input: &[[u8; 16]]) {
        if input.is_empty() {
            return;
        }
        // SAFETY: only a `HaveCryptoExt` token builds `self`, proving the CPU
        // has PMULL.
        unsafe { ghash_pmull::ghash_asm(xi, &self.htable, input) }
    }
}

impl GhashTable {
    /// Wipes and frees what the table keeps on the heap, VG's key context:
    /// a whole-value wipe of a key holding this table, which skips its drop,
    /// must call this first.
    pub(crate) fn release(&mut self) {
        if let Self::Pmull(PmullTable { vg, .. }) = self {
            vg.wipe();
        }
    }
}

// SAFETY: integers only.
unsafe impl low::generic::zeroise::Zeroable for [u64; 2] {}

impl Drop for PmullTable {
    fn drop(&mut self) {
        low::zeroise(&mut self.htable);
    }
}

pub(crate) struct Ghash<'a> {
    pub(crate) table: &'a GhashTable,
    /// The running hash, in the byte order of a block, as every kernel holds
    /// it in memory.
    pub(crate) current: [u8; 16],
}

impl<'a> Ghash<'a> {
    pub(crate) fn new(table: &'a GhashTable) -> Self {
        Self {
            table,
            current: [0; 16],
        }
    }

    /// Input `bytes` to the computation.
    ///
    /// `bytes` is zero-padded, if required.
    pub(crate) fn add(&mut self, bytes: &[u8]) {
        let (blocks, tail) = bytes.as_chunks::<16>();
        self.add_blocks(blocks);
        if !tail.is_empty() {
            let mut last = [0u8; 16];
            #[expect(
                clippy::indexing_slicing,
                reason = "an as_chunks::<16> tail is under 16 bytes"
            )]
            last[..tail.len()].copy_from_slice(tail);
            self.add_blocks(&[last]);
        }
    }

    fn add_blocks(&mut self, blocks: &[[u8; 16]]) {
        match self.table {
            GhashTable::Pmull(table) => table.ghash(&mut self.current, blocks),
            GhashTable::Neon(table) => table.ghash(&mut self.current, blocks),
        }
    }
}

/// Accumulates `x` times a power of H, read as `htable` holds it: `hs`, its
/// halves swapped, and the half of `m` that `mul_m` takes, its Karatsuba
/// middle term. Swapping `x` lines it up with `hs` and also sums its halves
/// into both lanes of `xx`, so the layout costs no extra instructions.
macro_rules! mul {
    ($lo:ident, $mi:ident, $hi:ident, $x:expr, $hs:expr, $m:expr, $mul_m:ident) => {
        let x = $x;
        let xs = vextq_u64(x, x, 1);

        let tlo = vmull_high_p64_fix(xs, $hs);
        $lo = veorq_u64(tlo, $lo);

        let xx = veorq_u64(xs, x);

        let thi = vmull_p64_fix(xs, $hs);
        $hi = veorq_u64(thi, $hi);

        let tmi = $mul_m(xx, $m);
        $mi = veorq_u64(tmi, $mi);
    };
}

macro_rules! reduce {
    ($lo:ident, $mi:ident, $hi:ident) => {{
        let $mi = veorq_u64($mi, $lo);
        let $mi = veorq_u64($mi, $hi);

        let ls = vextq_u64($lo, $lo, 1);
        let $lo = vmull_p64_fix(GF128_POLY_HI, $lo);
        let $mi = veorq_u64($mi, ls);
        let $mi = veorq_u64($mi, $lo);

        let ms = vextq_u64($mi, $mi, 1);
        let $mi = vmull_p64_fix(GF128_POLY_HI, $mi);
        let $hi = veorq_u64($hi, ms);
        let $hi = veorq_u64($hi, $mi);
        $hi
    }};
}

/// The GHASH of `n` blocks from zero, with one reduction per eight: of a
/// group of `k` blocks, the first, plus the hash of the groups before it, is
/// multiplied by H^k, the next by H^(k-1), and so on. The first group takes
/// what is left over from eights.
pub(crate) struct Aggregate<'a> {
    table: &'a PmullTable,
    /// The power of H the next block is multiplied by, or zero when it
    /// starts a group.
    power: usize,
    lo: uint64x2_t,
    mi: uint64x2_t,
    hi: uint64x2_t,
}

impl<'a> Aggregate<'a> {
    /// Starts a hash of `n` blocks, at least one.
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "n > 0 is asserted, so (n - 1) % 8 + 1 is 1 to 8"
    )]
    pub(crate) fn new(table: &'a PmullTable, n: usize) -> Self {
        assert!(n > 0);
        Self {
            table,
            power: (n - 1) % 8 + 1,
            lo: zero(),
            mi: zero(),
            hi: zero(),
        }
    }

    /// Adds the next block, in memory order.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "power is 0 to 8 and reset to 8 at 0, so power - 1 < 8 = POWERS.len(), whose entries index the \
                  12 vectors and 24 words of htable"
    )]
    #[target_feature(enable = "neon,aes")]
    #[inline]
    pub(crate) fn add(&mut self, block: uint8x16_t) {
        // For H^p, `htable`'s index of its swapped halves, and of the 64-bit
        // word holding its Karatsuba middle term.
        const POWERS: [(usize, usize); 8] = [
            (0, 2),
            (2, 3),
            (3, 8),
            (5, 9),
            (6, 14),
            (8, 15),
            (9, 20),
            (11, 21),
        ];
        let (mut lo, mut mi, mut hi) = (self.lo, self.mi, self.hi);
        let mut x = reverse(block);
        if self.power == 0 {
            x = veorq_u64(x, reduce!(lo, mi, hi));
            (lo, mi, hi) = (zero(), zero(), zero());
            self.power = 8;
        }
        self.power -= 1;
        let (hs, m) = POWERS[self.power];
        mul!(
            lo,
            mi,
            hi,
            x,
            from_words(self.table.htable[hs]),
            vdupq_n_u64(self.table.htable[m / 2][m % 2]),
            vmull_p64_fix
        );
        (self.lo, self.mi, self.hi) = (lo, mi, hi);
    }

    /// The hash, in memory order.
    #[target_feature(enable = "neon,aes")]
    #[inline]
    pub(crate) fn finish(self) -> uint8x16_t {
        let (lo, mi, hi) = (self.lo, self.mi, self.hi);
        vreinterpretq_u8_u64(reverse(vreinterpretq_u8_u64(reduce!(lo, mi, hi))))
    }
}

/// Reverses `block`'s bytes, between memory order and the big-endian integer
/// [`Aggregate`] multiplies. [`Ghash::current`] stays in memory order.
#[target_feature(enable = "neon")]
#[inline]
fn reverse(block: uint8x16_t) -> uint64x2_t {
    let r = vreinterpretq_u64_u8(vrev64q_u8(block));
    vextq_u64(r, r, 1)
}

// the intrinsics exist, but have the wrong types :(

#[inline]
#[target_feature(enable = "neon,aes")]
fn vmull_p64_fix(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
    let a = vgetq_lane_u64::<0>(a);
    let b = vgetq_lane_u64::<0>(b);
    let p = vmull_p64(a, b);
    // SAFETY: uint64x2_t and u128 have the same representation
    unsafe { mem::transmute(p) }
}

#[inline]
#[target_feature(enable = "neon,aes")]
fn vmull_high_p64_fix(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
    let a = vgetq_lane_u64::<1>(a);
    let b = vgetq_lane_u64::<1>(b);
    let p = vmull_p64(a, b);
    // SAFETY: uint64x2_t and u128 have the same representation
    unsafe { mem::transmute(p) }
}

#[inline]
fn zero() -> uint64x2_t {
    // SAFETY: u128 and uint64x2_t have the same size and meaning of bits
    unsafe { mem::transmute(0u128) }
}

#[inline]
fn from_u128(u: u128) -> uint64x2_t {
    // SAFETY: u128 and uint64x2_t have the same size and meaning of bits
    unsafe { mem::transmute(u) }
}

#[inline]
fn from_words(words: [u64; 2]) -> uint64x2_t {
    from_u128((words[0] as u128) | ((words[1] as u128) << 64))
}

// SAFETY: u128 and uint64x2_t have the same size and meaning of bits
const GF128_POLY_HI: uint64x2_t =
    unsafe { mem::transmute(0xc2000000_00000000_c2000000_00000000u128) };

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::low::generic::ghash as model;

    #[test]
    fn pairwise() {
        check(0, b"");
        check(0, b"hello");
        check(1, b"");
        check(1, b"hello");
        let k = 0x00112233_44556677_8899aabb_ccddeeffu128;
        check(k, b"hello");
        check(k, b"hello world!");
        check(k, &[b'a'; 32]);
        check(k, &[b'b'; 64]);
        check(k, &[b'c'; 512 + 64 + 32 + 16]);

        let mut pattern = [0; 512 + 64 + 32 + 16];
        for (i, p) in pattern.iter_mut().enumerate() {
            *p = i as u8;
        }
        check(k, &pattern);

        let k = 0xffeeeedd_ffeeeedd_ff0000dd_ff0000ddu128;
        for (i, p) in pattern.iter_mut().enumerate() {
            *p = 0xf0 | (i & 0xf) as u8;
        }
        check(k, &pattern);
    }

    // Checks both tables the CPU can build, not only the one it picks, in
    // one call and split at a block boundary.
    fn check(key: u128, input: &[u8]) {
        let tb = model::GhashTable::new(key);
        let mut b = model::Ghash::new(&tb);
        b.add(input);
        let fb = b.into_bytes();

        let mut tables = vec![GhashTable::Neon(NeonTable::new(&key.to_be_bytes()))];
        if let Some(token) = HaveCryptoExt::check() {
            tables.push(GhashTable::Pmull(PmullTable::new(key, token)));
        }
        for ta in &tables {
            let mut a = Ghash::new(ta);
            a.add(input);
            assert_eq!(a.current, fb, "for input: {input:02x?}");

            let split = input.len().min(16);
            let mut a = Ghash::new(ta);
            a.add(&input[..split]);
            a.add(&input[split..]);
            assert_eq!(a.current, fb, "for input: {input:02x?}, split");
        }
    }
}
