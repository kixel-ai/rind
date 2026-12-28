// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

/// The four-way Keccak sampler can share a lane with keygen's noise or public-key hash.
#[cfg(rind_backend = "x86_64")]
pub(crate) fn mlkem_keygen_interleaves() -> bool {
    use x86_64::cpu::{HaveAvx2, HaveAvx512Vl};

    HaveAvx2::check().is_some() && HaveAvx512Vl::check().is_none()
}

/// Both Apple's two SHA3 pairs and the scalar/SHA3-NEON hybrid can fill the fourth lane.
#[cfg(rind_backend = "aarch64")]
pub(crate) fn mlkem_keygen_interleaves() -> bool {
    use aarch64::cpu::HaveSha3;

    HaveSha3::check().is_some()
}

/// Whether x86_64 runs the eight-way AVX-512 Keccak-f permutation.
#[cfg(rind_backend = "x86_64")]
pub(crate) fn mlkem_sample_8x_keccak() -> bool {
    use x86_64::cpu::HaveAvx512Vl;

    HaveAvx512Vl::check().is_some()
}
