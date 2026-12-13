// Copyright 2017-2024 The OpenSSL Project Authors. All Rights Reserved.
// Copyright 2014 Cryptography Research, Inc.
// SPDX-License-Identifier: Apache-2.0

//! Adapted from Mike Hamburg's ossl_gf_mul and ossl_gf_sqr in OpenSSL
//! 3.5.9, crypto/ec/curve448/arch_64/f_impl64.c. With t = 2^224,
//! t² = t + 1 mod p. Karatsuba thus gives (a + bt)(c + dt) as
//! ac + bd + ((a+b)(c+d) - ac)t. Apply the same identity to each
//! coefficient that crosses the half boundary.

use super::{Field, Loose};

const MASK: u64 = (1 << 56) - 1;

#[inline(always)]
fn wide(x: u64, y: u64) -> u128 {
    u128::from(x).wrapping_mul(u128::from(y))
}

/// For radix R = 2^56, each input limb is at most 3R. The largest
/// accumulator sums four products bounded by (6R)(9R), plus a carry,
/// well below 2^128. Each subtracted term also appears in the sum.
#[expect(
    clippy::indexing_slicing,
    reason = "i and j are below 4, i-j in the first loop and i+4-j in the second are below 4"
)]
#[cfg_attr(
    not(test),
    expect(
        clippy::arithmetic_side_effects,
        reason = "indices are in the two halves of an 8-limb array, subtracting j only from a value at least j"
    )
)]
pub(super) fn mul(Loose(a): Loose, Loose(b): Loose) -> Field {
    let mut c = [0; 8];
    let mut aa = [0; 4];
    let mut bb = [0; 4];
    let mut bbb = [0; 4];
    for i in 0..4 {
        aa[i] = a[i].wrapping_add(a[i + 4]);
        bb[i] = b[i].wrapping_add(b[i + 4]);
        bbb[i] = bb[i].wrapping_add(b[i + 4]);
    }
    let mut lo = 0u128;
    let mut hi = 0u128;
    for i in 0..4 {
        let mut cross = 0u128;
        for j in 0..=i {
            cross = cross.wrapping_add(wide(a[j], b[i - j]));
            hi = hi.wrapping_add(wide(aa[j], bb[i - j]));
            lo = lo.wrapping_add(wide(a[j + 4], b[i - j + 4]));
        }
        for j in i + 1..4 {
            cross = cross.wrapping_add(wide(a[j], b[i + 8 - j]));
            hi = hi.wrapping_add(wide(aa[j], bbb[i + 4 - j]));
            lo = lo.wrapping_add(wide(a[j + 4], bb[i + 4 - j]));
        }
        hi = hi.wrapping_sub(cross);
        lo = lo.wrapping_add(cross);
        c[i] = lo as u64 & MASK;
        c[i + 4] = hi as u64 & MASK;
        lo >>= 56;
        hi >>= 56;
    }
    // Fold carries at 2^448 and 2^224. One extra carry per half
    // restores fiat's tight bound (a limb may equal the radix).
    lo = lo.wrapping_add(hi).wrapping_add(c[4].into());
    hi = hi.wrapping_add(c[0].into());
    c[4] = lo as u64 & MASK;
    c[0] = hi as u64 & MASK;
    let a = c[5].wrapping_add((lo >> 56) as u64);
    let b = c[1].wrapping_add((hi >> 56) as u64);
    c[5] = a & MASK;
    c[1] = b & MASK;
    c[6] = c[6].wrapping_add(a >> 56);
    c[2] = c[2].wrapping_add(b >> 56);
    Field(c)
}

/// The symmetric product, folding the degree-three cross terms first.
#[expect(
    clippy::indexing_slicing,
    reason = "each i in 0..4 indexes one of four limbs per half"
)]
#[cfg_attr(
    not(test),
    expect(clippy::arithmetic_side_effects, reason = "i + 4 is at most 7")
)]
pub(super) fn square(Loose(a): Loose) -> Field {
    let mut c = [0; 8];
    let mut aa = [0; 4];
    for i in 0..4 {
        aa[i] = a[i].wrapping_add(a[i + 4]);
    }
    let mut accum2 = wide(a[0], a[3]);
    let mut accum0 = wide(aa[0], aa[3]);
    let mut accum1 = wide(a[4], a[7]);

    accum2 = accum2.wrapping_add(wide(a[1], a[2]));
    accum0 = accum0.wrapping_add(wide(aa[1], aa[2]));
    accum1 = accum1.wrapping_add(wide(a[5], a[6]));

    accum0 = accum0.wrapping_sub(accum2);
    accum1 = accum1.wrapping_add(accum2);

    c[3] = (accum1 as u64) << 1 & MASK;
    c[7] = (accum0 as u64) << 1 & MASK;

    accum0 >>= 55;
    accum1 >>= 55;

    accum0 = accum0.wrapping_add(wide(aa[1].wrapping_mul(2), aa[3]));
    accum1 = accum1.wrapping_add(wide(a[5].wrapping_mul(2), a[7]));
    accum0 = accum0.wrapping_add(wide(aa[2], aa[2]));
    accum1 = accum1.wrapping_add(accum0);

    accum0 = accum0.wrapping_sub(wide(a[1].wrapping_mul(2), a[3]));
    accum1 = accum1.wrapping_add(wide(a[6], a[6]));

    accum2 = wide(a[0], a[0]);
    accum1 = accum1.wrapping_sub(accum2);
    accum0 = accum0.wrapping_add(accum2);

    accum0 = accum0.wrapping_sub(wide(a[2], a[2]));
    accum1 = accum1.wrapping_add(wide(aa[0], aa[0]));
    accum0 = accum0.wrapping_add(wide(a[4], a[4]));

    c[0] = (accum0 as u64) & MASK;
    c[4] = (accum1 as u64) & MASK;

    accum0 >>= 56;
    accum1 >>= 56;

    accum2 = wide(aa[2].wrapping_mul(2), aa[3]);
    accum0 = accum0.wrapping_sub(wide(a[2].wrapping_mul(2), a[3]));
    accum1 = accum1.wrapping_add(wide(a[6].wrapping_mul(2), a[7]));

    accum1 = accum1.wrapping_add(accum2);
    accum0 = accum0.wrapping_add(accum2);

    accum2 = wide(a[0].wrapping_mul(2), a[1]);
    accum1 = accum1.wrapping_add(wide(aa[0].wrapping_mul(2), aa[1]));
    accum0 = accum0.wrapping_add(wide(a[4].wrapping_mul(2), a[5]));

    accum1 = accum1.wrapping_sub(accum2);
    accum0 = accum0.wrapping_add(accum2);

    c[1] = (accum0 as u64) & MASK;
    c[5] = (accum1 as u64) & MASK;

    accum0 >>= 56;
    accum1 >>= 56;

    accum2 = wide(aa[3], aa[3]);
    accum0 = accum0.wrapping_sub(wide(a[3], a[3]));
    accum1 = accum1.wrapping_add(wide(a[7], a[7]));

    accum1 = accum1.wrapping_add(accum2);
    accum0 = accum0.wrapping_add(accum2);

    accum2 = wide(a[0].wrapping_mul(2), a[2]);
    accum1 = accum1.wrapping_add(wide(aa[0].wrapping_mul(2), aa[2]));
    accum0 = accum0.wrapping_add(wide(a[4].wrapping_mul(2), a[6]));

    accum2 = accum2.wrapping_add(wide(a[1], a[1]));
    accum1 = accum1.wrapping_add(wide(aa[1], aa[1]));
    accum0 = accum0.wrapping_add(wide(a[5], a[5]));

    accum1 = accum1.wrapping_sub(accum2);
    accum0 = accum0.wrapping_add(accum2);

    c[2] = (accum0 as u64) & MASK;
    c[6] = (accum1 as u64) & MASK;

    accum0 >>= 56;
    accum1 >>= 56;

    accum0 = accum0.wrapping_add(u128::from(c[3]));
    accum1 = accum1.wrapping_add(u128::from(c[7]));
    c[3] = (accum0 as u64) & MASK;
    c[7] = (accum1 as u64) & MASK;

    accum0 >>= 56;
    accum1 >>= 56;
    let mid = c[4].wrapping_add((accum0 as u64).wrapping_add(accum1 as u64));
    c[4] = mid & MASK;
    c[5] = c[5].wrapping_add(mid >> 56);
    let low = c[0].wrapping_add(accum1 as u64);
    c[0] = low & MASK;
    c[1] = c[1].wrapping_add(low >> 56);
    Field(c)
}
