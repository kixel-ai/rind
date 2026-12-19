// Ported from the Argon2 reference implementation.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::arch::x86_64::*;

use core::mem::MaybeUninit;

use super::super::generic::argon2::{Argon2Block, Argon2Out};

/// Raw ABI entry used by the assembly boundary.
#[inline(never)]
pub(crate) unsafe fn compress_raw(
    dst: *mut [u64; 128],
    a: *const [u64; 128],
    b: *const [u64; 128],
    xor_dst: bool,
) {
    unsafe {
        let out = if xor_dst {
            Argon2Out::Xor(&mut *dst.cast::<Argon2Block>())
        } else {
            Argon2Out::Set(&mut *dst.cast::<MaybeUninit<Argon2Block>>())
        };
        compress(&*a.cast::<Argon2Block>(), &*b.cast::<Argon2Block>(), out);
    }
}

#[target_feature(enable = "avx2")]
pub(crate) fn compress(x: &Argon2Block, y: &Argon2Block, out: Argon2Out<'_>) {
    // SAFETY: `i` is below 32, so the 32 bytes read lie in the block, whose
    // 64-byte alignment aligns them.
    let load = |block: *const Argon2Block, i: usize| unsafe {
        _mm256_load_si256(block.cast::<__m256i>().add(i))
    };
    let (out, xor) = match out {
        Argon2Out::Set(out) => (out.as_mut_ptr(), false),
        Argon2Out::Xor(out) => (core::ptr::from_mut(out), true),
    };

    // Built without zeroing first: every vector is written before it is read.
    let mut state: [__m256i; 32] =
        core::array::from_fn(|i| _mm256_xor_si256(load(x, i), load(y, i)));
    // Only an `Xor` block is read, and it holds a whole initialized block.
    #[expect(clippy::indexing_slicing, reason = "from_fn's i < 32 = state.len()")]
    let r: [__m256i; 32] = core::array::from_fn(|i| match xor {
        true => _mm256_xor_si256(state[i], load(out, i)),
        false => state[i],
    });

    // Each eight vectors hold two rows.
    for rows in state.as_chunks_mut::<8>().0 {
        let [a0, b0, c0, d0, a1, b1, c1, d1] = rows.each_mut();
        round_rows(a0, a1, b0, b1, c0, c1, d0, d1);
    }
    for i in 0..4 {
        let [a0, a1, b0, b1, c0, c1, d0, d1] = columns(&mut state, i);
        round_columns(a0, a1, b0, b1, c0, c1, d0, d1);
    }

    for (i, (state, r)) in state.iter().zip(r).enumerate() {
        let word = _mm256_xor_si256(*state, r);
        // SAFETY: as `load`, writing.
        unsafe { _mm256_store_si256(out.cast::<__m256i>().add(i), word) };
    }
}

// Columns `2 * i` and `2 * i + 1`: the vector at `i` of each row, in place.
fn columns(state: &mut [__m256i; 32], i: usize) -> [&mut __m256i; 8] {
    let mut picked = state.iter_mut().skip(i).step_by(4);
    core::array::from_fn(|_| {
        picked
            .next()
            .expect("every fourth of 32 vectors from i < 4 is eight")
    })
}

// P over two rows: GB down their columns, then their diagonals, which
// rotating each row's B, C, and D by one, two, and three words lines up.
#[target_feature(enable = "avx2")]
#[inline]
#[expect(
    clippy::too_many_arguments,
    reason = "Aeneas needs a separate borrow per register"
)]
fn round_rows(
    a0: &mut __m256i,
    a1: &mut __m256i,
    b0: &mut __m256i,
    b1: &mut __m256i,
    c0: &mut __m256i,
    c1: &mut __m256i,
    d0: &mut __m256i,
    d1: &mut __m256i,
) {
    gb(a0, b0, c0, d0);
    gb(a1, b1, c1, d1);
    *b0 = _mm256_permute4x64_epi64(*b0, 0b00_11_10_01);
    *c0 = _mm256_permute4x64_epi64(*c0, 0b01_00_11_10);
    *d0 = _mm256_permute4x64_epi64(*d0, 0b10_01_00_11);
    *b1 = _mm256_permute4x64_epi64(*b1, 0b00_11_10_01);
    *c1 = _mm256_permute4x64_epi64(*c1, 0b01_00_11_10);
    *d1 = _mm256_permute4x64_epi64(*d1, 0b10_01_00_11);
    gb(a0, b0, c0, d0);
    gb(a1, b1, c1, d1);
    *b0 = _mm256_permute4x64_epi64(*b0, 0b10_01_00_11);
    *c0 = _mm256_permute4x64_epi64(*c0, 0b01_00_11_10);
    *d0 = _mm256_permute4x64_epi64(*d0, 0b00_11_10_01);
    *b1 = _mm256_permute4x64_epi64(*b1, 0b10_01_00_11);
    *c1 = _mm256_permute4x64_epi64(*c1, 0b01_00_11_10);
    *d1 = _mm256_permute4x64_epi64(*d1, 0b00_11_10_01);
}

// P over two columns, each of whose pair of words in a row is half a vector.
// The diagonals need words from both vectors of each of B and D, which blends
// gather and a swap of each 128-bit half's words puts in place.
#[target_feature(enable = "avx2")]
#[inline]
#[expect(
    clippy::too_many_arguments,
    reason = "Aeneas needs a separate borrow per register"
)]
fn round_columns(
    a0: &mut __m256i,
    a1: &mut __m256i,
    b0: &mut __m256i,
    b1: &mut __m256i,
    c0: &mut __m256i,
    c1: &mut __m256i,
    d0: &mut __m256i,
    d1: &mut __m256i,
) {
    let swap = |x: __m256i| _mm256_permute4x64_epi64(x, 0b10_11_00_01);
    gb(a0, b0, c0, d0);
    gb(a1, b1, c1, d1);
    (*b0, *b1) = (
        swap(_mm256_blend_epi32(*b0, *b1, 0x33)),
        swap(_mm256_blend_epi32(*b0, *b1, 0xcc)),
    );
    core::mem::swap(c0, c1);
    (*d0, *d1) = (
        swap(_mm256_blend_epi32(*d0, *d1, 0xcc)),
        swap(_mm256_blend_epi32(*d0, *d1, 0x33)),
    );
    gb(a0, b0, c0, d0);
    gb(a1, b1, c1, d1);
    (*b0, *b1) = (
        swap(_mm256_blend_epi32(*b0, *b1, 0xcc)),
        swap(_mm256_blend_epi32(*b0, *b1, 0x33)),
    );
    core::mem::swap(c0, c1);
    (*d0, *d1) = (
        swap(_mm256_blend_epi32(*d0, *d1, 0x33)),
        swap(_mm256_blend_epi32(*d0, *d1, 0xcc)),
    );
}

// RFC 9106's GB on each of four lanes.
#[target_feature(enable = "avx2")]
#[inline]
fn gb(a: &mut __m256i, b: &mut __m256i, c: &mut __m256i, d: &mut __m256i) {
    let rotr24 = _mm256_setr_epi8(
        3, 4, 5, 6, 7, 0, 1, 2, 11, 12, 13, 14, 15, 8, 9, 10, 3, 4, 5, 6, 7, 0, 1, 2, 11, 12, 13,
        14, 15, 8, 9, 10,
    );
    let rotr16 = _mm256_setr_epi8(
        2, 3, 4, 5, 6, 7, 0, 1, 10, 11, 12, 13, 14, 15, 8, 9, 2, 3, 4, 5, 6, 7, 0, 1, 10, 11, 12,
        13, 14, 15, 8, 9,
    );
    *a = fbla(*a, *b);
    *d = _mm256_shuffle_epi32(_mm256_xor_si256(*d, *a), 0b10_11_00_01);
    *c = fbla(*c, *d);
    *b = _mm256_shuffle_epi8(_mm256_xor_si256(*b, *c), rotr24);
    *a = fbla(*a, *b);
    *d = _mm256_shuffle_epi8(_mm256_xor_si256(*d, *a), rotr16);
    *c = fbla(*c, *d);
    let x = _mm256_xor_si256(*b, *c);
    *b = _mm256_xor_si256(_mm256_srli_epi64(x, 63), _mm256_add_epi64(x, x));
}

#[target_feature(enable = "avx2")]
#[inline]
fn fbla(x: __m256i, y: __m256i) -> __m256i {
    let product = _mm256_mul_epu32(x, y);
    _mm256_add_epi64(_mm256_add_epi64(x, y), _mm256_add_epi64(product, product))
}

/// Prefetches a block into L1 without exposing its contents.
pub(crate) fn prefetch(block: *const Argon2Block) {
    for offset in (0..size_of::<Argon2Block>()).step_by(64) {
        // SAFETY: prefetch never faults and has no architecturally visible result.
        unsafe { _mm_prefetch(block.cast::<i8>().wrapping_add(offset), _MM_HINT_T0) };
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::low::generic::argon2::assert_matches_portable;

    #[test]
    fn matches_portable() {
        let Some(_) = HaveAvx2::check() else { return };
        // SAFETY: AVX2 checked above.
        assert_matches_portable(|x, y, out| unsafe { compress(x, y, out) });
    }
}
