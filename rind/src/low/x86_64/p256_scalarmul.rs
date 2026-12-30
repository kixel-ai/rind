// generated source. do not edit.
// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Scalar multiplication for P-256
// Input scalar[4], point[8]; output res[8]
//
// extern void p256_scalarmul
//   (uint64_t res[static 8],const uint64_t scalar[static 4],
//     const uint64_t point[static 8]);
//
// Given scalar = n and point = P, assumed to be on the NIST elliptic
// curve P-256, returns the point (X,Y) = n * P. The input and output
// are affine points, and in the case of the point at infinity as
// the result, (0,0) is returned.
//
// Standard x86-64 ABI: RDI = res, RSI = scalar, RDX = point
// Microsoft x64 ABI:   RCX = res, RDX = scalar, R8 = point
// ----------------------------------------------------------------------------

// Transliterated from s2n-bignum's x86/p256/p256_scalarmul.S.
pub(crate) fn p256_scalarmul(res: &mut [u64; 8], scalar: &[u64; 4], point: &[u64; 8]) {
    // SAFETY: The arrays cover all reads and writes and the output is
    // disjoint. Dispatch checks BMI2 and ADX for the accelerated variant.
    unsafe { asm_call!(unsafe extern "sysv64" p256_scalarmul_asm(res, scalar, point)) }
}

#[unsafe(naked)]
unsafe extern "sysv64" fn p256_scalarmul_asm(
    res: *mut [u64; 8],
    scalar: *const [u64; 4],
    point: *const [u64; 8],
) {
    core::arch::naked_asm!(include_str!("p256_scalarmul.s"));
}

#[cfg(all(test, rind_abi_check, rind_std))]
#[test]
fn abi() {
    if !(std::arch::is_x86_feature_detected!("adx") && std::arch::is_x86_feature_detected!("bmi2"))
    {
        return;
    }
    p256_scalarmul(
        &mut crate::low::abi::Aligned([0; 8]).0,
        &crate::low::abi::Aligned([0; 4]).0,
        &crate::low::abi::Aligned([0; 8]).0,
    );
}
