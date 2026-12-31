// generated source. do not edit.
#![allow(
    non_upper_case_globals,
    unused_macros,
    unused_imports,
    reason = "generated from assembly: constants keep their assembly names, and a routine uses only some of the shared macros"
)]
use crate::low::macros::*;

// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Montgomery square, z := (x^2 / 2^384) mod p_384
// Input x[6]; output z[6]
//
//    extern void bignum_montsqr_p384_alt(uint64_t z[static 6],
//                                        const uint64_t x[static 6]);
//
// Does z := (x^2 / 2^384) mod p_384, assuming x^2 <= 2^384 * p_384, which is
// guaranteed in particular if x < p_384 initially (the "intended" case).
//
// Standard ARM ABI: X0 = z, X1 = x
// ----------------------------------------------------------------------------

// Transliterated from s2n-bignum's arm/p384/bignum_montsqr_p384_alt.S.
/// Montgomery square, z := (x^2 / 2^384) mod p_384
///
/// Input x[6]; output z[6]
///
/// Does z := (x^2 / 2^384) mod p_384, assuming x^2 <= 2^384 * p_384, which is
/// guaranteed in particular if x < p_384 initially (the "intended" case).
#[inline(never)]
pub(crate) fn bignum_montsqr_p384(z: &mut [u64; 6], x: &[u64; 6]) {
    // SAFETY: inline assembly. see [crate::low::inline_assembly_safety] for safety info.
    unsafe {
        core::arch::asm!(

        // Save registers

        Q!("    stp             " "x19, x20, [sp, #-64] !"),
        Q!("    stp             " "x21, x22, [sp, # (16 + 0)]"),
        Q!("    stp             " "x23, x24, [sp, # (32 + 0)]"),
        Q!("    stp             " "x25, x26, [sp, # (48 + 0)]"),

        // Main computation
        //
        // The full 12-word square is formed first (cross products, doubling and
        // then the diagonal terms), followed by six Montgomery steps.
        //
        // Each Montgomery step needs no multiplications. Since -p_384^-1 == 2^32 + 1
        // (mod 2^64), the multiplier for the bottom word t is w = t + (t << 32)
        // (mod 2^64), and adding w * p_384 = w * 2^384 - w * c, where
        // c = 2^384 - p_384 = 2^128 + 2^96 - 2^32 + 1, is done by subtracting the
        // three-word value (w * c - t) / 2^64 = [w + h; l - h'] from the next three
        // words, where l = t << 32, h = w >> 32 and h' = h + carry(t + l). The borrow
        // out of that subtraction is deferred to the next step, and the w * 2^384
        // terms are all added at the end, followed by a final conditional subtraction
        // of p_384. The next bottom word is also computed directly as the low word
        // of the subtraction, off the borrow chain, to shorten the critical path.
        //
        // The instruction order was chosen by a simple list scheduler targeting
        // Neoverse V2, which overlaps the first Montgomery step with the squaring
        // and each step with the next, and the register allocation is arbitrary.
        // Each Montgomery step starts with the lsl #32 of its bottom word. Only the
        // final borrow propagation, the addition of the w * 2^384 terms and the final
        // correction appear as contiguous blocks, at the end.

        Q!("    ldp             " "x3, x4, [x1]"),
        Q!("    ldp             " "x5, x6, [x1, #16]"),
        Q!("    ldp             " "x1, x7, [x1, #32]"),
        Q!("    mov             " "x8, #0xffffffff"),
        Q!("    mov             " "x9, #1"),
        Q!("    mul             " "x10, x3, x4"),
        Q!("    mul             " "x11, x3, x3"),
        Q!("    umulh           " "x12, x3, x4"),
        Q!("    umulh           " "x13, x3, x3"),
        Q!("    mul             " "x14, x3, x5"),
        Q!("    umulh           " "x15, x3, x5"),
        Q!("    lsl             " "x16, x11, #32"),
        Q!("    adds            " "x12, x14, x12"),
        Q!("    mul             " "x14, x3, x6"),
        Q!("    adcs            " "x14, x14, x15"),
        Q!("    mul             " "x15, x3, x1"),
        Q!("    umulh           " "x17, x3, x6"),
        Q!("    adcs            " "x15, x15, x17"),
        Q!("    mul             " "x17, x3, x7"),
        Q!("    umulh           " "x19, x3, x1"),
        Q!("    adcs            " "x17, x17, x19"),
        Q!("    umulh           " "x3, x3, x7"),
        Q!("    adc             " "x3, x3, xzr"),
        Q!("    mul             " "x19, x4, x5"),
        Q!("    adds            " "x14, x14, x19"),
        Q!("    mul             " "x19, x4, x6"),
        Q!("    adcs            " "x15, x15, x19"),
        Q!("    mul             " "x19, x4, x1"),
        Q!("    adcs            " "x17, x17, x19"),
        Q!("    mul             " "x19, x4, x7"),
        Q!("    adcs            " "x3, x3, x19"),
        Q!("    adc             " "x19, xzr, xzr"),
        Q!("    umulh           " "x20, x4, x5"),
        Q!("    adds            " "x15, x15, x20"),
        Q!("    umulh           " "x20, x4, x6"),
        Q!("    adcs            " "x17, x17, x20"),
        Q!("    umulh           " "x20, x4, x1"),
        Q!("    adcs            " "x3, x3, x20"),
        Q!("    umulh           " "x20, x4, x7"),
        Q!("    adc             " "x19, x19, x20"),
        Q!("    mul             " "x20, x5, x6"),
        Q!("    adds            " "x17, x17, x20"),
        Q!("    mul             " "x20, x5, x1"),
        Q!("    adcs            " "x3, x3, x20"),
        Q!("    mul             " "x20, x5, x7"),
        Q!("    adcs            " "x19, x19, x20"),
        Q!("    adc             " "x20, xzr, xzr"),
        Q!("    umulh           " "x21, x5, x6"),
        Q!("    adds            " "x3, x3, x21"),
        Q!("    umulh           " "x21, x5, x1"),
        Q!("    adcs            " "x19, x19, x21"),
        Q!("    umulh           " "x21, x5, x7"),
        Q!("    adc             " "x20, x20, x21"),
        Q!("    mul             " "x21, x6, x1"),
        Q!("    adds            " "x19, x19, x21"),
        Q!("    mul             " "x21, x6, x7"),
        Q!("    adcs            " "x20, x20, x21"),
        Q!("    adc             " "x21, xzr, xzr"),
        Q!("    umulh           " "x22, x6, x1"),
        Q!("    adds            " "x20, x20, x22"),
        Q!("    umulh           " "x22, x6, x7"),
        Q!("    adc             " "x21, x21, x22"),
        Q!("    mul             " "x22, x1, x7"),
        Q!("    adds            " "x21, x21, x22"),
        Q!("    adc             " "x22, xzr, xzr"),
        Q!("    adds            " "x10, x10, x10"),
        Q!("    adcs            " "x12, x12, x12"),
        Q!("    adcs            " "x14, x14, x14"),
        Q!("    adcs            " "x15, x15, x15"),
        Q!("    adcs            " "x17, x17, x17"),
        Q!("    adcs            " "x3, x3, x3"),
        Q!("    adcs            " "x19, x19, x19"),
        Q!("    adcs            " "x20, x20, x20"),
        Q!("    adcs            " "x21, x21, x21"),
        Q!("    umulh           " "x23, x1, x7"),
        Q!("    add             " "x22, x22, x23"),
        Q!("    adcs            " "x22, x22, x22"),
        Q!("    adc             " "x23, xzr, xzr"),
        Q!("    mul             " "x24, x4, x4"),
        Q!("    adds            " "x11, x11, x16"),
        Q!("    lsr             " "x25, x11, #32"),
        Q!("    cinc            " "x26, x25, cs"),
        Q!("    umulh           " "x4, x4, x4"),
        Q!("    adds            " "x10, x10, x13"),
        Q!("    adcs            " "x12, x12, x24"),
        Q!("    adcs            " "x4, x14, x4"),
        Q!("    mul             " "x13, x5, x5"),
        Q!("    adcs            " "x13, x15, x13"),
        Q!("    umulh           " "x5, x5, x5"),
        Q!("    adcs            " "x5, x17, x5"),
        Q!("    mul             " "x14, x6, x6"),
        Q!("    adcs            " "x3, x3, x14"),
        Q!("    umulh           " "x6, x6, x6"),
        Q!("    adcs            " "x6, x19, x6"),
        Q!("    mul             " "x14, x1, x1"),
        Q!("    adcs            " "x14, x20, x14"),
        Q!("    umulh           " "x1, x1, x1"),
        Q!("    adcs            " "x1, x21, x1"),
        Q!("    mul             " "x15, x7, x7"),
        Q!("    adcs            " "x15, x22, x15"),
        Q!("    umulh           " "x7, x7, x7"),
        Q!("    adc             " "x7, x23, x7"),
        Q!("    sub             " "x17, x10, x16"),
        Q!("    add             " "x17, x17, x26"),
        Q!("    subs            " "x16, x16, x26"),
        Q!("    sbc             " "x19, x25, xzr"),
        Q!("    lsl             " "x20, x17, #32"),
        Q!("    adds            " "x19, x19, x11"),
        Q!("    adc             " "x21, xzr, xzr"),
        Q!("    cmp             " "x10, x16"),
        Q!("    sbcs            " "x10, x12, x19"),
        Q!("    sbcs            " "x4, x4, x21"),
        Q!("    cset            " "x12, lo"),
        Q!("    adds            " "x16, x17, x20"),
        Q!("    lsr             " "x17, x16, #32"),
        Q!("    cinc            " "x19, x17, cs"),
        Q!("    sub             " "x21, x10, x20"),
        Q!("    add             " "x21, x21, x19"),
        Q!("    subs            " "x19, x20, x19"),
        Q!("    sbc             " "x17, x17, xzr"),
        Q!("    lsl             " "x20, x21, #32"),
        Q!("    adds            " "x17, x17, x16"),
        Q!("    adc             " "x12, x12, xzr"),
        Q!("    cmp             " "x10, x19"),
        Q!("    sbcs            " "x4, x4, x17"),
        Q!("    sbcs            " "x10, x13, x12"),
        Q!("    cset            " "x12, lo"),
        Q!("    adds            " "x13, x21, x20"),
        Q!("    lsr             " "x17, x13, #32"),
        Q!("    cinc            " "x19, x17, cs"),
        Q!("    sub             " "x21, x4, x20"),
        Q!("    add             " "x21, x21, x19"),
        Q!("    subs            " "x19, x20, x19"),
        Q!("    sbc             " "x17, x17, xzr"),
        Q!("    lsl             " "x20, x21, #32"),
        Q!("    adds            " "x17, x17, x13"),
        Q!("    adc             " "x12, x12, xzr"),
        Q!("    cmp             " "x4, x19"),
        Q!("    sbcs            " "x4, x10, x17"),
        Q!("    sbcs            " "x5, x5, x12"),
        Q!("    cset            " "x10, lo"),
        Q!("    adds            " "x12, x21, x20"),
        Q!("    lsr             " "x17, x12, #32"),
        Q!("    cinc            " "x19, x17, cs"),
        Q!("    sub             " "x21, x4, x20"),
        Q!("    add             " "x21, x21, x19"),
        Q!("    subs            " "x19, x20, x19"),
        Q!("    sbc             " "x17, x17, xzr"),
        Q!("    lsl             " "x20, x21, #32"),
        Q!("    adds            " "x17, x17, x12"),
        Q!("    adc             " "x10, x10, xzr"),
        Q!("    cmp             " "x4, x19"),
        Q!("    sbcs            " "x4, x5, x17"),
        Q!("    sbcs            " "x3, x3, x10"),
        Q!("    cset            " "x5, lo"),
        Q!("    adds            " "x10, x21, x20"),
        Q!("    lsr             " "x17, x10, #32"),
        Q!("    cinc            " "x19, x17, cs"),
        Q!("    sub             " "x21, x4, x20"),
        Q!("    add             " "x21, x21, x19"),
        Q!("    subs            " "x19, x20, x19"),
        Q!("    sbc             " "x17, x17, xzr"),
        Q!("    lsl             " "x20, x21, #32"),
        Q!("    adds            " "x17, x17, x10"),
        Q!("    adc             " "x5, x5, xzr"),
        Q!("    cmp             " "x4, x19"),
        Q!("    sbcs            " "x3, x3, x17"),
        Q!("    sbcs            " "x4, x6, x5"),
        Q!("    cset            " "x5, lo"),
        Q!("    adds            " "x6, x21, x20"),
        Q!("    lsr             " "x17, x6, #32"),
        Q!("    cinc            " "x19, x17, cs"),
        Q!("    sub             " "x21, x3, x20"),
        Q!("    add             " "x21, x21, x19"),
        Q!("    subs            " "x19, x20, x19"),
        Q!("    sbc             " "x17, x17, xzr"),
        Q!("    adds            " "x17, x17, x6"),
        Q!("    adc             " "x5, x5, xzr"),
        Q!("    cmp             " "x3, x19"),
        Q!("    sbcs            " "x3, x4, x17"),
        Q!("    sbcs            " "x4, x14, x5"),
        Q!("    sbcs            " "x1, x1, xzr"),
        Q!("    sbcs            " "x5, x15, xzr"),
        Q!("    sbcs            " "x7, x7, xzr"),
        Q!("    sbc             " "x14, xzr, xzr"),
        Q!("    adds            " "x11, x21, x11"),
        Q!("    adcs            " "x3, x3, x16"),
        Q!("    adcs            " "x4, x4, x13"),
        Q!("    adcs            " "x1, x1, x12"),
        Q!("    adcs            " "x5, x5, x10"),
        Q!("    adcs            " "x6, x7, x6"),
        Q!("    adc             " "x7, x14, xzr"),
        Q!("    subs            " "x10, x11, x8"),
        Q!("    adcs            " "x8, x3, x8"),
        Q!("    adcs            " "x9, x4, x9"),
        Q!("    adcs            " "x12, x1, xzr"),
        Q!("    adcs            " "x13, x5, xzr"),
        Q!("    adcs            " "x14, x6, xzr"),
        Q!("    sbcs            " "xzr, x7, xzr"),
        Q!("    csel            " "x7, x11, x10, lo"),
        Q!("    csel            " "x3, x3, x8, lo"),
        Q!("    csel            " "x4, x4, x9, lo"),
        Q!("    csel            " "x1, x1, x12, lo"),
        Q!("    csel            " "x5, x5, x13, lo"),
        Q!("    csel            " "x6, x6, x14, lo"),
        Q!("    stp             " "x7, x3, [x0]"),
        Q!("    stp             " "x4, x1, [x0, #16]"),
        Q!("    stp             " "x5, x6, [x0, #32]"),

        // Restore registers

        Q!("    ldp             " "x25, x26, [sp, # (48 + 0)]"),
        Q!("    ldp             " "x23, x24, [sp, # (32 + 0)]"),
        Q!("    ldp             " "x21, x22, [sp, # (16 + 0)]"),
        Q!("    ldp             " "x19, x20, [sp], # (64 + 0)"),

        inout("x0") z.as_mut_ptr() => _,
        inout("x1") x.as_ptr() => _,
        // clobbers
        out("x10") _,
        out("x11") _,
        out("x12") _,
        out("x13") _,
        out("x14") _,
        out("x15") _,
        out("x16") _,
        out("x17") _,
        out("x20") _,
        out("x21") _,
        out("x22") _,
        out("x23") _,
        out("x24") _,
        out("x25") _,
        out("x26") _,
        out("x3") _,
        out("x4") _,
        out("x5") _,
        out("x6") _,
        out("x7") _,
        out("x8") _,
        out("x9") _,
            )
    };
}

#[cfg(all(test, rind_abi_check, rind_std))]
#[test]
fn abi() {
    crate::low::abi::call!(
        bignum_montsqr_p384,
        &mut crate::low::abi::Aligned([0; 6]).0,
        &crate::low::abi::Aligned([0; 6]).0
    );
}
