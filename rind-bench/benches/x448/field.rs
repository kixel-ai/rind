// Copyright 2017-2023 The OpenSSL Project Authors. All Rights Reserved.
// Copyright 2014 Cryptography Research, Inc.
// SPDX-License-Identifier: Apache-2.0

//! Compare the OpenSSL arch_32/f_impl32.c (2017-2023) and fiat-crypto after restoring fiat bounds.
use std::hint::black_box;

use fiat_crypto::p448_solinas_32::{
    fiat_p448_carry, fiat_p448_carry_mul, fiat_p448_carry_square,
    fiat_p448_loose_field_element as Loose, fiat_p448_tight_field_element as Field,
};
const LIMBS: usize = 16;
type Word = u32;
type Wide = u64;

const HALF: usize = LIMBS / 2;
const BITS: u32 = Word::BITS - Word::BITS / 8;
const MASK: Word = (1 << BITS) - 1;

#[inline(always)]
fn wide(x: Word, y: Word) -> Wide {
    Wide::from(x).wrapping_mul(Wide::from(y))
}

fn mul(Loose(a): Loose, rhs: Loose) -> Field {
    let b = {
        let mut reduced = Field([0; LIMBS]);
        fiat_p448_carry(&mut reduced, &rhs);
        reduced.0
    };
    let mut c = [0; LIMBS];
    let mut aa = [0; HALF];
    let mut bb = [0; HALF];
    for i in 0..HALF {
        aa[i] = a[i].wrapping_add(a[i + HALF]);
        bb[i] = b[i].wrapping_add(b[i + HALF]);
    }
    let mut lo = 0u64;
    let mut hi = 0u64;
    for j in 0..HALF {
        let mut cross = 0u64;
        for i in 0..=j {
            cross = cross.wrapping_add(wide(a[j - i], b[i]));
            hi = hi.wrapping_add(wide(aa[j - i], bb[i]));
            lo = lo.wrapping_add(wide(a[HALF + j - i], b[HALF + i]));
        }
        hi = hi.wrapping_sub(cross);
        lo = lo.wrapping_add(cross);
        let mut cross = 0u64;
        for i in j + 1..HALF {
            lo = lo.wrapping_sub(wide(a[HALF + j - i], b[i]));
            cross = cross.wrapping_add(wide(aa[HALF + j - i], bb[i]));
            hi = hi.wrapping_add(wide(a[LIMBS + j - i], b[HALF + i]));
        }
        hi = hi.wrapping_add(cross);
        lo = lo.wrapping_add(cross);
        c[j] = lo as Word & MASK;
        c[j + HALF] = hi as Word & MASK;
        lo >>= BITS;
        hi >>= BITS;
    }
    // Fold carries at 2^448 and 2^224. One extra carry per half
    // restores fiat's tight bound (a limb may equal the radix).
    lo = lo.wrapping_add(hi).wrapping_add(c[HALF].into());
    hi = hi.wrapping_add(c[0].into());
    c[HALF] = lo as Word & MASK;
    c[0] = hi as Word & MASK;
    let a = c[HALF + 1].wrapping_add((lo >> BITS) as Word);
    let b = c[1].wrapping_add((hi >> BITS) as Word);
    c[HALF + 1] = a & MASK;
    c[1] = b & MASK;
    c[HALF + 2] = c[HALF + 2].wrapping_add(a >> BITS);
    c[2] = c[2].wrapping_add(b >> BITS);
    Field(c)
}

const A: Loose = Loose([0x1234567; 16]);
const B: Loose = Loose([0x7654321; 16]);
mod x448_fiat_mul {
    use super::*;
    #[swole::bench]
    fn rind() {
        let mut c = Field([0; 16]);
        fiat_p448_carry_mul(&mut c, &black_box(A), &black_box(B));
        black_box(c);
    }
}
mod x448_fiat_square {
    use super::*;
    #[swole::bench]
    fn rind() {
        let mut c = Field([0; 16]);
        fiat_p448_carry_square(&mut c, &black_box(A));
        black_box(c);
    }
}
mod x448_openssl_mul {
    use super::*;
    #[swole::bench]
    fn rind() {
        black_box(mul(black_box(A), black_box(B)));
    }
}
mod x448_openssl_square {
    use super::*;
    #[swole::bench]
    fn rind() {
        let a = black_box(A);
        black_box(mul(a, a));
    }
}
