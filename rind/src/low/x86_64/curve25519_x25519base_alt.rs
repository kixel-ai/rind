// generated source. do not edit.
// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// The x25519 function for curve25519 on base element 9
// Input scalar[4]; output res[4]
//
// extern void curve25519_x25519base_alt
//   (uint64_t res[static 4],const uint64_t scalar[static 4]);
//
// The function has a second prototype considering the arguments as arrays
// of bytes rather than 64-bit words. The underlying code is the same, since
// the x86 platform is little-endian.
//
// extern void curve25519_x25519base_byte_alt
//   (uint8_t res[static 32],const uint8_t scalar[static 32]);
//
// Given a scalar n, returns the X coordinate of n * G where G = (9,...) is
// the standard generator. The scalar is first slightly modified/mangled
// as specified in the relevant RFC (https://www.rfc-editor.org/rfc/rfc7748).
//
// Standard x86-64 ABI: RDI = res, RSI = scalar
// Microsoft x64 ABI:   RCX = res, RDX = scalar
// ----------------------------------------------------------------------------
// Transliterated from s2n-bignum's x86/curve25519/curve25519_x25519base_alt.S.
pub(crate) fn curve25519_x25519base_alt(res: &mut [u64; 4], scalar: &[u64; 4]) {
    // SAFETY: The arrays cover all reads and writes and the output is
    // disjoint. Dispatch checks BMI2 and ADX for the accelerated variant.
    unsafe { asm_call!(unsafe extern "sysv64" curve25519_x25519base_alt_asm(res, scalar)) }
}

#[unsafe(naked)]
unsafe extern "sysv64" fn curve25519_x25519base_alt_asm(
    res: *mut [u64; 4],
    scalar: *const [u64; 4],
) {
    core::arch::naked_asm!(include_str!("curve25519_x25519base_alt.s"), curve25519_x25519base_alt_constant = sym super::curve25519_x25519base::curve25519_x25519base_constant);
}

#[cfg(all(test, rind_abi_check, rind_std))]
#[test]
fn abi() {
    curve25519_x25519base_alt(
        &mut crate::low::abi::Aligned([0; 4]).0,
        &crate::low::abi::Aligned([0; 4]).0,
    );
}
