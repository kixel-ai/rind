// generated source. do not edit.
// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Montgomery-Jacobian form scalar multiplication for P-384
// Input scalar[6], point[18]; output res[18]
//
// extern void p384_montjscalarmul
//   (uint64_t res[static 18],
//    const uint64_t scalar[static 6],
//    const uint64_t point[static 18]);
//
// This function is a variant of its affine point version p384_scalarmul.
// Here, input and output points are assumed to be in Jacobian form with
// their coordinates in the Montgomery domain. Thus, if priming indicates
// Montgomery form, x' = (2^384 * x) mod p_384 etc., each point argument
// is a triple (x',y',z') representing the affine point (x/z^2,y/z^3) when
// z' is nonzero or the point at infinity (group identity) if z' = 0.
//
// Given scalar = n and point = P, assumed to be on the NIST elliptic
// curve P-384, returns a representation of n * P. If the result is the
// point at infinity (either because the input point was or because the
// scalar was a multiple of n_384) then the output is guaranteed to
// represent the point at infinity, i.e. to have its z coordinate zero.
//
// Standard x86-64 ABI: RDI = res, RSI = scalar, RDX = point
// Microsoft x64 ABI:   RCX = res, RDX = scalar, R8 = point
// ----------------------------------------------------------------------------

// Transliterated from s2n-bignum's x86/p384/p384_montjscalarmul.S.
pub(crate) fn p384_montjscalarmul(res: &mut [u64; 18], scalar: &[u64; 6], point: &[u64; 18]) {
    // SAFETY: The arrays cover all reads and writes and the output is
    // disjoint. Dispatch checks BMI2 and ADX for the accelerated variant.
    unsafe { asm_call!(unsafe extern "sysv64" p384_montjscalarmul_asm(res, scalar, point)) }
}

#[unsafe(naked)]
unsafe extern "sysv64" fn p384_montjscalarmul_asm(
    res: *mut [u64; 18],
    scalar: *const [u64; 6],
    point: *const [u64; 18],
) {
    core::arch::naked_asm!(include_str!("p384_montjscalarmul.s"));
}

#[cfg(all(test, rind_abi_check, rind_std))]
#[test]
fn abi() {
    if !(std::arch::is_x86_feature_detected!("adx") && std::arch::is_x86_feature_detected!("bmi2"))
    {
        return;
    }
    p384_montjscalarmul(
        &mut crate::low::abi::Aligned([0; 18]).0,
        &crate::low::abi::Aligned([0; 6]).0,
        &crate::low::abi::Aligned([0; 18]).0,
    );
}
