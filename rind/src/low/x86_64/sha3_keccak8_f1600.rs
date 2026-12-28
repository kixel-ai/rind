// Written for Graviola by Joe Birr-Pixton, 2026.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Keccak-f1600 on eight states at once, one in each 64-bit element of an
//! AVX-512 vector.

use super::cpu::HaveAvx512Vl;
use super::sha3_keccak_lanes::{CONSTANTS, deinterleave, interleave, permute8};

/// Computes Keccak-f1600 on the first `n` of the eight states in `a`, from
/// one to eight. With AVX-512, two or more run all eight at once, which on
/// Zen 5 costs less than one four-way AVX2 permutation; one runs alone, and
/// without AVX-512 they run as `generic::keccak8` runs them. The states past
/// `n` are left unspecified.
#[inline]
pub(crate) fn sha3_keccak_nof8_f1600(a: &mut [[u64; 25]; 8], n: usize, rc: &[u64; 24]) {
    match HaveAvx512Vl::check() {
        // SAFETY: `HaveAvx512Vl` proves AVX-512 F.
        Some(_) if n > 1 => unsafe { permute(a) },
        _ => crate::low::generic::keccak8::sha3_keccak_nof8_f1600(a, n, rc),
    }
}

/// Whether `sha3_keccak_nof8_f1600` takes no longer for eight states than for
/// two.
#[cfg(feature = "ml-dsa")]
#[inline]
pub(crate) fn keccak8_together() -> bool {
    HaveAvx512Vl::check().is_some()
}

/// All eight states at once.
#[target_feature(enable = "avx512f")]
fn permute(a: &mut [[u64; 25]; 8]) {
    let mut v = Lanes([[0; 8]; 25]);
    interleave(&mut v.0, a);
    permute8(&mut v.0, &CONSTANTS);
    deinterleave(a, &v.0);
}

/// Eight interleaved states, aligned so that no vector crosses a cache line.
#[repr(C, align(64))]
struct Lanes([[u64; 8]; 25]);

#[cfg(test)]
mod test;
