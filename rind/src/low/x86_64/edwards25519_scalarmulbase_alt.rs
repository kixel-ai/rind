// generated source. do not edit.
// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Scalar multiplication for the edwards25519 standard basepoint
// Input scalar[4]; output res[8]
//
// extern void edwards25519_scalarmulbase_alt
//   (uint64_t res[static 8],const uint64_t scalar[static 4]);
//
// Given a scalar n, returns point (X,Y) = n * B where B = (...,4/5) is
// the standard basepoint for the edwards25519 (Ed25519) curve.
//
// Standard x86-64 ABI: RDI = res, RSI = scalar
// Microsoft x64 ABI:   RCX = res, RDX = scalar
// ----------------------------------------------------------------------------
// Transliterated from s2n-bignum's x86/curve25519/edwards25519_scalarmulbase_alt.S.
pub(crate) fn edwards25519_scalarmulbase_alt(res: &mut [u64; 8], scalar: &[u64; 4]) {
    // SAFETY: The arrays cover all reads and writes and the output is
    // disjoint. Dispatch checks BMI2 and ADX for the accelerated variant.
    unsafe { asm_call!(unsafe extern "sysv64" edwards25519_scalarmulbase_alt_asm(res, scalar)) }
}

#[unsafe(naked)]
unsafe extern "sysv64" fn edwards25519_scalarmulbase_alt_asm(
    res: *mut [u64; 8],
    scalar: *const [u64; 4],
) {
    core::arch::naked_asm!(include_str!("edwards25519_scalarmulbase_alt.s"), edwards25519_scalarmulbase_alt_constant = sym super::edwards25519_scalarmulbase::edwards25519_scalarmulbase_constant);
}

#[cfg(all(test, rind_abi_check, rind_std))]
#[test]
fn abi() {
    edwards25519_scalarmulbase_alt(
        &mut crate::low::abi::Aligned([0; 8]).0,
        &crate::low::abi::Aligned([0; 4]).0,
    );
}
