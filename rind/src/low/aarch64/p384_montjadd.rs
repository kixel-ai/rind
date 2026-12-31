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
// Point addition on NIST curve P-384 in Montgomery-Jacobian coordinates
//
//    extern void p384_montjadd_alt(uint64_t p3[static 18],
//                                  const uint64_t p1[static 18],
//                                  const uint64_t p2[static 18]);
//
// Does p3 := p1 + p2 where all points are regarded as Jacobian triples with
// each coordinate in the Montgomery domain, i.e. x' = (2^384 * x) mod p_384.
// A Jacobian triple (x',y',z') represents affine point (x/z^2,y/z^3).
//
// Standard ARM ABI: X0 = p3, X1 = p1, X2 = p2
// ----------------------------------------------------------------------------

// Size of individual field elements

macro_rules! NUMSIZE {
    () => {
        "48"
    };
}

// Stable homes for input arguments during main code sequence

macro_rules! input_z {
    () => {
        "x0"
    };
}
macro_rules! input_x {
    () => {
        "x29"
    };
}
macro_rules! input_y {
    () => {
        "x30"
    };
}

// Pointer-offset pairs for inputs and outputs

macro_rules! x_1 { () => { Q!(input_x!() ", #0") } }
macro_rules! y_1 { () => { Q!(input_x!() ", # " NUMSIZE!()) } }
macro_rules! z_1 { () => { Q!(input_x!() ", # (2 * " NUMSIZE!() ")") } }

macro_rules! x_2 { () => { Q!(input_y!() ", #0") } }
macro_rules! y_2 { () => { Q!(input_y!() ", # " NUMSIZE!()) } }
macro_rules! z_2 { () => { Q!(input_y!() ", # (2 * " NUMSIZE!() ")") } }

macro_rules! x_3 { () => { Q!(input_z!() ", #0") } }
macro_rules! y_3 { () => { Q!(input_z!() ", # " NUMSIZE!()) } }
macro_rules! z_3 { () => { Q!(input_z!() ", # (2 * " NUMSIZE!() ")") } }

// Pointer-offset pairs for temporaries, with some aliasing
// #NSPACE is the total stack needed for these temporaries

macro_rules! z1sq { () => { Q!("sp, # (" NUMSIZE!() "* 0)") } }
macro_rules! ww { () => { Q!("sp, # (" NUMSIZE!() "* 0)") } }
macro_rules! resx { () => { Q!("sp, # (" NUMSIZE!() "* 0)") } }

macro_rules! yd { () => { Q!("sp, # (" NUMSIZE!() "* 1)") } }
macro_rules! y2a { () => { Q!("sp, # (" NUMSIZE!() "* 1)") } }

macro_rules! x2a { () => { Q!("sp, # (" NUMSIZE!() "* 2)") } }
macro_rules! zzx2 { () => { Q!("sp, # (" NUMSIZE!() "* 2)") } }

macro_rules! zz { () => { Q!("sp, # (" NUMSIZE!() "* 3)") } }
macro_rules! t1 { () => { Q!("sp, # (" NUMSIZE!() "* 3)") } }

macro_rules! t2 { () => { Q!("sp, # (" NUMSIZE!() "* 4)") } }
macro_rules! x1a { () => { Q!("sp, # (" NUMSIZE!() "* 4)") } }
macro_rules! zzx1 { () => { Q!("sp, # (" NUMSIZE!() "* 4)") } }
macro_rules! resy { () => { Q!("sp, # (" NUMSIZE!() "* 4)") } }

macro_rules! xd { () => { Q!("sp, # (" NUMSIZE!() "* 5)") } }
macro_rules! z2sq { () => { Q!("sp, # (" NUMSIZE!() "* 5)") } }
macro_rules! resz { () => { Q!("sp, # (" NUMSIZE!() "* 5)") } }

macro_rules! y1a { () => { Q!("sp, # (" NUMSIZE!() "* 6)") } }

macro_rules! NSPACE { () => { Q!(NUMSIZE!() "* 7") } }

// Corresponds exactly to bignum_montmul_p384_alt

macro_rules! montmul_p384 {
    ($P0:expr, $P1:expr, $P2:expr) => { Q!(
        "ldp x3, x4, [" $P1 "];\n"
        "ldr x5, [" $P2 "];\n"
        "ldr x6, [" $P2 "+ 8];\n"
        "mov x7, #0xffffffff;\n"
        "mov x8, #1;\n"
        "ldp x9, x10, [" $P1 "+ 16];\n"
        "ldp x1, x11, [" $P1 "+ 32];\n"
        "ldr x12, [" $P2 "+ 16];\n"
        "ldr x13, [" $P2 "+ 24];\n"
        "ldr x14, [" $P2 "+ 32];\n"
        "ldr x2, [" $P2 "+ 40];\n"
        "mul x15, x3, x5;\n"
        "umulh x16, x3, x5;\n"
        "mul x17, x4, x5;\n"
        "umulh x19, x4, x5;\n"
        "mul x20, x9, x5;\n"
        "lsl x21, x15, #32;\n"
        "mul x22, x3, x6;\n"
        "umulh x23, x9, x5;\n"
        "mul x24, x4, x6;\n"
        "adds x16, x17, x16;\n"
        "adcs x17, x20, x19;\n"
        "mul x19, x10, x5;\n"
        "adcs x19, x19, x23;\n"
        "mul x20, x1, x5;\n"
        "umulh x23, x10, x5;\n"
        "adcs x20, x20, x23;\n"
        "mul x23, x11, x5;\n"
        "umulh x25, x1, x5;\n"
        "adcs x23, x23, x25;\n"
        "umulh x5, x11, x5;\n"
        "adc x5, x5, xzr;\n"
        "adds x15, x15, x21;\n"
        "lsr x25, x15, #32;\n"
        "cinc x26, x25, cs;\n"
        "umulh x27, x3, x6;\n"
        "sub x28, x16, x21;\n"
        "subs x21, x21, x26;\n"
        "sbc x25, x25, xzr;\n"
        "add x26, x28, x26;\n"
        "adds x25, x25, x15;\n"
        "adc x28, xzr, xzr;\n"
        "cmp x16, x21;\n"
        "sbcs x16, x17, x25;\n"
        "sbcs x17, x19, x28;\n"
        "cset x19, lo;\n"
        "adds x21, x26, x22;\n"
        "adcs x16, x16, x24;\n"
        "mul x22, x9, x6;\n"
        "adcs x17, x17, x22;\n"
        "mul x22, x10, x6;\n"
        "adcs x20, x20, x22;\n"
        "mul x22, x1, x6;\n"
        "adcs x22, x23, x22;\n"
        "mul x23, x11, x6;\n"
        "adcs x5, x5, x23;\n"
        "adc x23, xzr, xzr;\n"
        "umulh x24, x4, x6;\n"
        "mul x25, x3, x12;\n"
        "adds x16, x16, x27;\n"
        "adcs x17, x17, x24;\n"
        "umulh x24, x9, x6;\n"
        "adcs x20, x20, x24;\n"
        "umulh x24, x10, x6;\n"
        "adcs x22, x22, x24;\n"
        "umulh x24, x1, x6;\n"
        "adcs x5, x5, x24;\n"
        "umulh x6, x11, x6;\n"
        "adc x6, x23, x6;\n"
        "mul x23, x4, x12;\n"
        "lsl x24, x21, #32;\n"
        "adds x21, x21, x24;\n"
        "lsr x26, x21, #32;\n"
        "cinc x27, x26, cs;\n"
        "sub x28, x16, x24;\n"
        "subs x24, x24, x27;\n"
        "sbc x26, x26, xzr;\n"
        "add x27, x28, x27;\n"
        "adds x26, x26, x21;\n"
        "adc x19, x19, xzr;\n"
        "cmp x16, x24;\n"
        "sbcs x16, x17, x26;\n"
        "sbcs x17, x20, x19;\n"
        "cset x19, lo;\n"
        "adds x20, x27, x25;\n"
        "adcs x16, x16, x23;\n"
        "mul x23, x9, x12;\n"
        "adcs x17, x17, x23;\n"
        "mul x23, x10, x12;\n"
        "adcs x22, x22, x23;\n"
        "mul x23, x1, x12;\n"
        "adcs x5, x5, x23;\n"
        "mul x23, x11, x12;\n"
        "adcs x6, x6, x23;\n"
        "adc x23, xzr, xzr;\n"
        "lsl x24, x20, #32;\n"
        "adds x20, x20, x24;\n"
        "lsr x25, x20, #32;\n"
        "cinc x26, x25, cs;\n"
        "umulh x27, x3, x12;\n"
        "adds x16, x16, x27;\n"
        "umulh x27, x4, x12;\n"
        "adcs x17, x17, x27;\n"
        "umulh x27, x9, x12;\n"
        "adcs x22, x22, x27;\n"
        "umulh x27, x10, x12;\n"
        "adcs x5, x5, x27;\n"
        "umulh x27, x1, x12;\n"
        "adcs x6, x6, x27;\n"
        "umulh x12, x11, x12;\n"
        "adc x12, x23, x12;\n"
        "sub x23, x16, x24;\n"
        "subs x24, x24, x26;\n"
        "sbc x25, x25, xzr;\n"
        "add x23, x23, x26;\n"
        "adds x25, x25, x20;\n"
        "adc x19, x19, xzr;\n"
        "cmp x16, x24;\n"
        "sbcs x16, x17, x25;\n"
        "sbcs x17, x22, x19;\n"
        "cset x19, lo;\n"
        "mul x22, x3, x13;\n"
        "adds x22, x23, x22;\n"
        "mul x23, x4, x13;\n"
        "adcs x16, x16, x23;\n"
        "mul x23, x9, x13;\n"
        "adcs x17, x17, x23;\n"
        "mul x23, x10, x13;\n"
        "adcs x5, x5, x23;\n"
        "mul x23, x1, x13;\n"
        "adcs x6, x6, x23;\n"
        "mul x23, x11, x13;\n"
        "adcs x12, x12, x23;\n"
        "adc x23, xzr, xzr;\n"
        "mul x24, x3, x14;\n"
        "umulh x25, x3, x13;\n"
        "adds x16, x16, x25;\n"
        "umulh x25, x4, x13;\n"
        "adcs x17, x17, x25;\n"
        "umulh x25, x9, x13;\n"
        "adcs x5, x5, x25;\n"
        "umulh x25, x10, x13;\n"
        "adcs x6, x6, x25;\n"
        "umulh x25, x1, x13;\n"
        "adcs x12, x12, x25;\n"
        "umulh x13, x11, x13;\n"
        "adc x13, x23, x13;\n"
        "lsl x23, x22, #32;\n"
        "adds x22, x22, x23;\n"
        "lsr x25, x22, #32;\n"
        "cinc x26, x25, cs;\n"
        "sub x27, x16, x23;\n"
        "subs x23, x23, x26;\n"
        "sbc x25, x25, xzr;\n"
        "add x26, x27, x26;\n"
        "adds x25, x25, x22;\n"
        "adc x19, x19, xzr;\n"
        "cmp x16, x23;\n"
        "sbcs x16, x17, x25;\n"
        "sbcs x5, x5, x19;\n"
        "cset x17, lo;\n"
        "adds x19, x26, x24;\n"
        "mul x23, x4, x14;\n"
        "adcs x16, x16, x23;\n"
        "mul x23, x9, x14;\n"
        "adcs x5, x5, x23;\n"
        "mul x23, x10, x14;\n"
        "adcs x6, x6, x23;\n"
        "mul x23, x1, x14;\n"
        "adcs x12, x12, x23;\n"
        "mul x23, x11, x14;\n"
        "adcs x13, x13, x23;\n"
        "adc x23, xzr, xzr;\n"
        "lsl x24, x19, #32;\n"
        "adds x19, x19, x24;\n"
        "lsr x25, x19, #32;\n"
        "cinc x26, x25, cs;\n"
        "mul x27, x3, x2;\n"
        "umulh x28, x3, x14;\n"
        "umulh x3, x3, x2;\n"
        "adds x16, x16, x28;\n"
        "umulh x28, x4, x14;\n"
        "adcs x5, x5, x28;\n"
        "umulh x28, x9, x14;\n"
        "adcs x6, x6, x28;\n"
        "umulh x28, x10, x14;\n"
        "adcs x12, x12, x28;\n"
        "umulh x28, x1, x14;\n"
        "adcs x13, x13, x28;\n"
        "umulh x14, x11, x14;\n"
        "adc x14, x23, x14;\n"
        "sub x23, x16, x24;\n"
        "subs x24, x24, x26;\n"
        "sbc x25, x25, xzr;\n"
        "add x23, x23, x26;\n"
        "adds x25, x25, x19;\n"
        "adc x17, x17, xzr;\n"
        "cmp x16, x24;\n"
        "sbcs x5, x5, x25;\n"
        "sbcs x6, x6, x17;\n"
        "cset x16, lo;\n"
        "adds x17, x23, x27;\n"
        "mul x23, x4, x2;\n"
        "adcs x5, x5, x23;\n"
        "mul x23, x9, x2;\n"
        "adcs x6, x6, x23;\n"
        "mul x23, x10, x2;\n"
        "adcs x12, x12, x23;\n"
        "mul x23, x1, x2;\n"
        "adcs x13, x13, x23;\n"
        "mul x23, x11, x2;\n"
        "adcs x14, x14, x23;\n"
        "adc x23, xzr, xzr;\n"
        "lsl x24, x17, #32;\n"
        "adds x17, x17, x24;\n"
        "lsr x25, x17, #32;\n"
        "cinc x26, x25, cs;\n"
        "umulh x4, x4, x2;\n"
        "adds x3, x5, x3;\n"
        "adcs x4, x6, x4;\n"
        "umulh x5, x9, x2;\n"
        "adcs x5, x12, x5;\n"
        "umulh x6, x10, x2;\n"
        "adcs x6, x13, x6;\n"
        "umulh x1, x1, x2;\n"
        "adcs x1, x14, x1;\n"
        "umulh x2, x11, x2;\n"
        "adc x2, x23, x2;\n"
        "sub x9, x3, x24;\n"
        "subs x10, x24, x26;\n"
        "sbc x11, x25, xzr;\n"
        "add x9, x9, x26;\n"
        "adds x11, x11, x17;\n"
        "adc x12, x16, xzr;\n"
        "cmp x3, x10;\n"
        "sbcs x3, x4, x11;\n"
        "sbcs x4, x5, x12;\n"
        "sbcs x5, x6, xzr;\n"
        "sbcs x1, x1, xzr;\n"
        "sbcs x2, x2, xzr;\n"
        "sbc x6, xzr, xzr;\n"
        "adds x9, x9, x15;\n"
        "adcs x3, x3, x21;\n"
        "adcs x4, x4, x20;\n"
        "adcs x5, x5, x22;\n"
        "adcs x1, x1, x19;\n"
        "adcs x2, x2, x17;\n"
        "adc x6, x6, xzr;\n"
        "subs x10, x9, x7;\n"
        "adcs x7, x3, x7;\n"
        "adcs x8, x4, x8;\n"
        "adcs x11, x5, xzr;\n"
        "adcs x12, x1, xzr;\n"
        "adcs x13, x2, xzr;\n"
        "sbcs xzr, x6, xzr;\n"
        "csel x6, x9, x10, lo;\n"
        "csel x3, x3, x7, lo;\n"
        "csel x4, x4, x8, lo;\n"
        "csel x5, x5, x11, lo;\n"
        "csel x1, x1, x12, lo;\n"
        "csel x2, x2, x13, lo;\n"
        "stp x6, x3, [" $P0 "];\n"
        "stp x4, x5, [" $P0 "+ 16];\n"
        "stp x1, x2, [" $P0 "+ 32]"
    )}
}

// Corresponds exactly to bignum_montsqr_p384_alt

macro_rules! montsqr_p384 {
    ($P0:expr, $P1:expr) => { Q!(
        "ldp x3, x4, [" $P1 "];\n"
        "ldp x5, x6, [" $P1 "+ 16];\n"
        "ldp x1, x7, [" $P1 "+ 32];\n"
        "mov x8, #0xffffffff;\n"
        "mov x9, #1;\n"
        "mul x10, x3, x4;\n"
        "mul x11, x3, x3;\n"
        "umulh x12, x3, x4;\n"
        "umulh x13, x3, x3;\n"
        "mul x14, x3, x5;\n"
        "umulh x15, x3, x5;\n"
        "lsl x16, x11, #32;\n"
        "adds x12, x14, x12;\n"
        "mul x14, x3, x6;\n"
        "adcs x14, x14, x15;\n"
        "mul x15, x3, x1;\n"
        "umulh x17, x3, x6;\n"
        "adcs x15, x15, x17;\n"
        "mul x17, x3, x7;\n"
        "umulh x19, x3, x1;\n"
        "adcs x17, x17, x19;\n"
        "umulh x3, x3, x7;\n"
        "adc x3, x3, xzr;\n"
        "mul x19, x4, x5;\n"
        "adds x14, x14, x19;\n"
        "mul x19, x4, x6;\n"
        "adcs x15, x15, x19;\n"
        "mul x19, x4, x1;\n"
        "adcs x17, x17, x19;\n"
        "mul x19, x4, x7;\n"
        "adcs x3, x3, x19;\n"
        "adc x19, xzr, xzr;\n"
        "umulh x20, x4, x5;\n"
        "adds x15, x15, x20;\n"
        "umulh x20, x4, x6;\n"
        "adcs x17, x17, x20;\n"
        "umulh x20, x4, x1;\n"
        "adcs x3, x3, x20;\n"
        "umulh x20, x4, x7;\n"
        "adc x19, x19, x20;\n"
        "mul x20, x5, x6;\n"
        "adds x17, x17, x20;\n"
        "mul x20, x5, x1;\n"
        "adcs x3, x3, x20;\n"
        "mul x20, x5, x7;\n"
        "adcs x19, x19, x20;\n"
        "adc x20, xzr, xzr;\n"
        "umulh x21, x5, x6;\n"
        "adds x3, x3, x21;\n"
        "umulh x21, x5, x1;\n"
        "adcs x19, x19, x21;\n"
        "umulh x21, x5, x7;\n"
        "adc x20, x20, x21;\n"
        "mul x21, x6, x1;\n"
        "adds x19, x19, x21;\n"
        "mul x21, x6, x7;\n"
        "adcs x20, x20, x21;\n"
        "adc x21, xzr, xzr;\n"
        "umulh x22, x6, x1;\n"
        "adds x20, x20, x22;\n"
        "umulh x22, x6, x7;\n"
        "adc x21, x21, x22;\n"
        "mul x22, x1, x7;\n"
        "adds x21, x21, x22;\n"
        "adc x22, xzr, xzr;\n"
        "adds x10, x10, x10;\n"
        "adcs x12, x12, x12;\n"
        "adcs x14, x14, x14;\n"
        "adcs x15, x15, x15;\n"
        "adcs x17, x17, x17;\n"
        "adcs x3, x3, x3;\n"
        "adcs x19, x19, x19;\n"
        "adcs x20, x20, x20;\n"
        "adcs x21, x21, x21;\n"
        "umulh x23, x1, x7;\n"
        "add x22, x22, x23;\n"
        "adcs x22, x22, x22;\n"
        "adc x23, xzr, xzr;\n"
        "mul x24, x4, x4;\n"
        "adds x11, x11, x16;\n"
        "lsr x25, x11, #32;\n"
        "cinc x26, x25, cs;\n"
        "umulh x4, x4, x4;\n"
        "adds x10, x10, x13;\n"
        "adcs x12, x12, x24;\n"
        "adcs x4, x14, x4;\n"
        "mul x13, x5, x5;\n"
        "adcs x13, x15, x13;\n"
        "umulh x5, x5, x5;\n"
        "adcs x5, x17, x5;\n"
        "mul x14, x6, x6;\n"
        "adcs x3, x3, x14;\n"
        "umulh x6, x6, x6;\n"
        "adcs x6, x19, x6;\n"
        "mul x14, x1, x1;\n"
        "adcs x14, x20, x14;\n"
        "umulh x1, x1, x1;\n"
        "adcs x1, x21, x1;\n"
        "mul x15, x7, x7;\n"
        "adcs x15, x22, x15;\n"
        "umulh x7, x7, x7;\n"
        "adc x7, x23, x7;\n"
        "sub x17, x10, x16;\n"
        "add x17, x17, x26;\n"
        "subs x16, x16, x26;\n"
        "sbc x19, x25, xzr;\n"
        "lsl x20, x17, #32;\n"
        "adds x19, x19, x11;\n"
        "adc x21, xzr, xzr;\n"
        "cmp x10, x16;\n"
        "sbcs x10, x12, x19;\n"
        "sbcs x4, x4, x21;\n"
        "cset x12, lo;\n"
        "adds x16, x17, x20;\n"
        "lsr x17, x16, #32;\n"
        "cinc x19, x17, cs;\n"
        "sub x21, x10, x20;\n"
        "add x21, x21, x19;\n"
        "subs x19, x20, x19;\n"
        "sbc x17, x17, xzr;\n"
        "lsl x20, x21, #32;\n"
        "adds x17, x17, x16;\n"
        "adc x12, x12, xzr;\n"
        "cmp x10, x19;\n"
        "sbcs x4, x4, x17;\n"
        "sbcs x10, x13, x12;\n"
        "cset x12, lo;\n"
        "adds x13, x21, x20;\n"
        "lsr x17, x13, #32;\n"
        "cinc x19, x17, cs;\n"
        "sub x21, x4, x20;\n"
        "add x21, x21, x19;\n"
        "subs x19, x20, x19;\n"
        "sbc x17, x17, xzr;\n"
        "lsl x20, x21, #32;\n"
        "adds x17, x17, x13;\n"
        "adc x12, x12, xzr;\n"
        "cmp x4, x19;\n"
        "sbcs x4, x10, x17;\n"
        "sbcs x5, x5, x12;\n"
        "cset x10, lo;\n"
        "adds x12, x21, x20;\n"
        "lsr x17, x12, #32;\n"
        "cinc x19, x17, cs;\n"
        "sub x21, x4, x20;\n"
        "add x21, x21, x19;\n"
        "subs x19, x20, x19;\n"
        "sbc x17, x17, xzr;\n"
        "lsl x20, x21, #32;\n"
        "adds x17, x17, x12;\n"
        "adc x10, x10, xzr;\n"
        "cmp x4, x19;\n"
        "sbcs x4, x5, x17;\n"
        "sbcs x3, x3, x10;\n"
        "cset x5, lo;\n"
        "adds x10, x21, x20;\n"
        "lsr x17, x10, #32;\n"
        "cinc x19, x17, cs;\n"
        "sub x21, x4, x20;\n"
        "add x21, x21, x19;\n"
        "subs x19, x20, x19;\n"
        "sbc x17, x17, xzr;\n"
        "lsl x20, x21, #32;\n"
        "adds x17, x17, x10;\n"
        "adc x5, x5, xzr;\n"
        "cmp x4, x19;\n"
        "sbcs x3, x3, x17;\n"
        "sbcs x4, x6, x5;\n"
        "cset x5, lo;\n"
        "adds x6, x21, x20;\n"
        "lsr x17, x6, #32;\n"
        "cinc x19, x17, cs;\n"
        "sub x21, x3, x20;\n"
        "add x21, x21, x19;\n"
        "subs x19, x20, x19;\n"
        "sbc x17, x17, xzr;\n"
        "adds x17, x17, x6;\n"
        "adc x5, x5, xzr;\n"
        "cmp x3, x19;\n"
        "sbcs x3, x4, x17;\n"
        "sbcs x4, x14, x5;\n"
        "sbcs x1, x1, xzr;\n"
        "sbcs x5, x15, xzr;\n"
        "sbcs x7, x7, xzr;\n"
        "sbc x14, xzr, xzr;\n"
        "adds x11, x21, x11;\n"
        "adcs x3, x3, x16;\n"
        "adcs x4, x4, x13;\n"
        "adcs x1, x1, x12;\n"
        "adcs x5, x5, x10;\n"
        "adcs x6, x7, x6;\n"
        "adc x7, x14, xzr;\n"
        "subs x10, x11, x8;\n"
        "adcs x8, x3, x8;\n"
        "adcs x9, x4, x9;\n"
        "adcs x12, x1, xzr;\n"
        "adcs x13, x5, xzr;\n"
        "adcs x14, x6, xzr;\n"
        "sbcs xzr, x7, xzr;\n"
        "csel x7, x11, x10, lo;\n"
        "csel x3, x3, x8, lo;\n"
        "csel x4, x4, x9, lo;\n"
        "csel x1, x1, x12, lo;\n"
        "csel x5, x5, x13, lo;\n"
        "csel x6, x6, x14, lo;\n"
        "stp x7, x3, [" $P0 "];\n"
        "stp x4, x1, [" $P0 "+ 16];\n"
        "stp x5, x6, [" $P0 "+ 32]"
    )}
}

// Corresponds exactly to bignum_sub_p384

macro_rules! sub_p384 {
    ($P0:expr, $P1:expr, $P2:expr) => { Q!(
        "ldp x5, x6, [" $P1 "];\n"
        "ldp x4, x3, [" $P2 "];\n"
        "subs x5, x5, x4;\n"
        "sbcs x6, x6, x3;\n"
        "ldp x7, x8, [" $P1 "+ 16];\n"
        "ldp x4, x3, [" $P2 "+ 16];\n"
        "sbcs x7, x7, x4;\n"
        "sbcs x8, x8, x3;\n"
        "ldp x9, x10, [" $P1 "+ 32];\n"
        "ldp x4, x3, [" $P2 "+ 32];\n"
        "sbcs x9, x9, x4;\n"
        "sbcs x10, x10, x3;\n"
        "csetm x3, lo;\n"
        "mov x4, #4294967295;\n"
        "and x4, x4, x3;\n"
        "adds x5, x5, x4;\n"
        "eor x4, x4, x3;\n"
        "adcs x6, x6, x4;\n"
        "mov x4, #-2;\n"
        "and x4, x4, x3;\n"
        "adcs x7, x7, x4;\n"
        "adcs x8, x8, x3;\n"
        "adcs x9, x9, x3;\n"
        "adc x10, x10, x3;\n"
        "stp x5, x6, [" $P0 "];\n"
        "stp x7, x8, [" $P0 "+ 16];\n"
        "stp x9, x10, [" $P0 "+ 32]"
    )}
}

// Transliterated from s2n-bignum's arm/p384/p384_montjadd_alt.S.
/// Point addition on NIST curve P-384 in Montgomery-Jacobian coordinates
///
/// Does p3 := p1 + p2 where all points are regarded as Jacobian triples with
/// each coordinate in the Montgomery domain, i.e. x' = (2^384 * x) mod p_384.
/// A Jacobian triple (x',y',z') represents affine point (x/z^2,y/z^3).
#[inline(never)]
pub(crate) fn p384_montjadd(p3: &mut [u64; 18], p1: &[u64; 18], p2: &[u64; 18]) {
    // SAFETY: inline assembly. see [crate::low::inline_assembly_safety] for safety info.
    unsafe {
        core::arch::asm!(

        // Save regs and make room on stack for temporary variables. All of
        // x19-x30 are saved: the field operations use x1-x28, while the input
        // pointers are kept in x29 and x30 and the output pointer stays in x0,
        // none of which they modify.
        // The frame offsets are written as numerals (NSPACE = 336 here)
        // because the AWS-LC FIPS delocator rejects composite expressions.

        Q!("    sub             " "sp, sp, # (432 + 0)"),
        Q!("    stp             " "x19, x20, [sp, # (336 + 0)]"),
        Q!("    stp             " "x21, x22, [sp, # (352 + 0)]"),
        Q!("    stp             " "x23, x24, [sp, # (368 + 0)]"),
        Q!("    stp             " "x25, x26, [sp, # (384 + 0)]"),
        Q!("    stp             " "x27, x28, [sp, # (400 + 0)]"),
        Q!("    stp             " "x29, x30, [sp, # (416 + 0)]"),

        // Move the input arguments to stable places

        Q!("    mov             " input_x!() ", x1"),
        Q!("    mov             " input_y!() ", x2"),

        // Main code, just a sequence of basic field operations
        // 12 * multiply + 4 * square + 7 * subtract

        montsqr_p384!(z1sq!(), z_1!()),
        montsqr_p384!(z2sq!(), z_2!()),

        montmul_p384!(y1a!(), z_2!(), y_1!()),
        montmul_p384!(y2a!(), z_1!(), y_2!()),

        montmul_p384!(x2a!(), z1sq!(), x_2!()),
        montmul_p384!(x1a!(), z2sq!(), x_1!()),
        montmul_p384!(y2a!(), z1sq!(), y2a!()),
        montmul_p384!(y1a!(), z2sq!(), y1a!()),

        sub_p384!(xd!(), x2a!(), x1a!()),
        sub_p384!(yd!(), y2a!(), y1a!()),

        montsqr_p384!(zz!(), xd!()),
        montsqr_p384!(ww!(), yd!()),

        montmul_p384!(zzx1!(), zz!(), x1a!()),
        montmul_p384!(zzx2!(), zz!(), x2a!()),

        sub_p384!(resx!(), ww!(), zzx1!()),
        sub_p384!(t1!(), zzx2!(), zzx1!()),

        montmul_p384!(xd!(), xd!(), z_1!()),

        sub_p384!(resx!(), resx!(), zzx2!()),

        sub_p384!(t2!(), zzx1!(), resx!()),

        montmul_p384!(t1!(), t1!(), y1a!()),
        montmul_p384!(resz!(), xd!(), z_2!()),
        montmul_p384!(t2!(), yd!(), t2!()),

        sub_p384!(resy!(), t2!(), t1!()),

        // Load in the z coordinates of the inputs to check for P1 = 0 and P2 = 0
        // The condition codes get set by a comparison (P2 != 0) - (P1 != 0)
        // So  "HI" <=> CF /\ ~ZF <=> P1 = 0 /\ ~(P2 = 0)
        // and "LO" <=> ~CF       <=> ~(P1 = 0) /\ P2 = 0

        Q!("    ldp             " "x24, x1, [" z_1!() "]"),
        Q!("    ldp             " "x2, x3, [" z_1!() "+ 16]"),
        Q!("    ldp             " "x4, x5, [" z_1!() "+ 32]"),

        Q!("    orr             " "x20, x24, x1"),
        Q!("    orr             " "x21, x2, x3"),
        Q!("    orr             " "x22, x4, x5"),
        Q!("    orr             " "x20, x20, x21"),
        Q!("    orr             " "x20, x20, x22"),
        Q!("    cmp             " "x20, xzr"),
        Q!("    cset            " "x20, ne"),

        Q!("    ldp             " "x6, x7, [" z_2!() "]"),
        Q!("    ldp             " "x8, x9, [" z_2!() "+ 16]"),
        Q!("    ldp             " "x10, x11, [" z_2!() "+ 32]"),

        Q!("    orr             " "x21, x6, x7"),
        Q!("    orr             " "x22, x8, x9"),
        Q!("    orr             " "x23, x10, x11"),
        Q!("    orr             " "x21, x21, x22"),
        Q!("    orr             " "x21, x21, x23"),
        Q!("    cmp             " "x21, xzr"),
        Q!("    cset            " "x21, ne"),

        Q!("    cmp             " "x21, x20"),

        // Multiplex the outputs accordingly, re-using the z's in registers

        Q!("    ldp             " "x12, x13, [" resz!() "]"),
        Q!("    csel            " "x12, x24, x12, lo"),
        Q!("    csel            " "x13, x1, x13, lo"),
        Q!("    csel            " "x12, x6, x12, hi"),
        Q!("    csel            " "x13, x7, x13, hi"),
        Q!("    ldp             " "x14, x15, [" resz!() "+ 16]"),
        Q!("    csel            " "x14, x2, x14, lo"),
        Q!("    csel            " "x15, x3, x15, lo"),
        Q!("    csel            " "x14, x8, x14, hi"),
        Q!("    csel            " "x15, x9, x15, hi"),
        Q!("    ldp             " "x16, x17, [" resz!() "+ 32]"),
        Q!("    csel            " "x16, x4, x16, lo"),
        Q!("    csel            " "x17, x5, x17, lo"),
        Q!("    csel            " "x16, x10, x16, hi"),
        Q!("    csel            " "x17, x11, x17, hi"),

        Q!("    ldp             " "x20, x21, [" x_1!() "]"),
        Q!("    ldp             " "x24, x1, [" resx!() "]"),
        Q!("    csel            " "x24, x20, x24, lo"),
        Q!("    csel            " "x1, x21, x1, lo"),
        Q!("    ldp             " "x20, x21, [" x_2!() "]"),
        Q!("    csel            " "x24, x20, x24, hi"),
        Q!("    csel            " "x1, x21, x1, hi"),

        Q!("    ldp             " "x20, x21, [" x_1!() "+ 16]"),
        Q!("    ldp             " "x2, x3, [" resx!() "+ 16]"),
        Q!("    csel            " "x2, x20, x2, lo"),
        Q!("    csel            " "x3, x21, x3, lo"),
        Q!("    ldp             " "x20, x21, [" x_2!() "+ 16]"),
        Q!("    csel            " "x2, x20, x2, hi"),
        Q!("    csel            " "x3, x21, x3, hi"),

        Q!("    ldp             " "x20, x21, [" x_1!() "+ 32]"),
        Q!("    ldp             " "x4, x5, [" resx!() "+ 32]"),
        Q!("    csel            " "x4, x20, x4, lo"),
        Q!("    csel            " "x5, x21, x5, lo"),
        Q!("    ldp             " "x20, x21, [" x_2!() "+ 32]"),
        Q!("    csel            " "x4, x20, x4, hi"),
        Q!("    csel            " "x5, x21, x5, hi"),

        Q!("    ldp             " "x20, x21, [" y_1!() "]"),
        Q!("    ldp             " "x6, x7, [" resy!() "]"),
        Q!("    csel            " "x6, x20, x6, lo"),
        Q!("    csel            " "x7, x21, x7, lo"),
        Q!("    ldp             " "x20, x21, [" y_2!() "]"),
        Q!("    csel            " "x6, x20, x6, hi"),
        Q!("    csel            " "x7, x21, x7, hi"),

        Q!("    ldp             " "x20, x21, [" y_1!() "+ 16]"),
        Q!("    ldp             " "x8, x9, [" resy!() "+ 16]"),
        Q!("    csel            " "x8, x20, x8, lo"),
        Q!("    csel            " "x9, x21, x9, lo"),
        Q!("    ldp             " "x20, x21, [" y_2!() "+ 16]"),
        Q!("    csel            " "x8, x20, x8, hi"),
        Q!("    csel            " "x9, x21, x9, hi"),

        Q!("    ldp             " "x20, x21, [" y_1!() "+ 32]"),
        Q!("    ldp             " "x10, x11, [" resy!() "+ 32]"),
        Q!("    csel            " "x10, x20, x10, lo"),
        Q!("    csel            " "x11, x21, x11, lo"),
        Q!("    ldp             " "x20, x21, [" y_2!() "+ 32]"),
        Q!("    csel            " "x10, x20, x10, hi"),
        Q!("    csel            " "x11, x21, x11, hi"),

        // Finally store back the multiplexed values

        Q!("    stp             " "x24, x1, [" x_3!() "]"),
        Q!("    stp             " "x2, x3, [" x_3!() "+ 16]"),
        Q!("    stp             " "x4, x5, [" x_3!() "+ 32]"),
        Q!("    stp             " "x6, x7, [" y_3!() "]"),
        Q!("    stp             " "x8, x9, [" y_3!() "+ 16]"),
        Q!("    stp             " "x10, x11, [" y_3!() "+ 32]"),
        Q!("    stp             " "x12, x13, [" z_3!() "]"),
        Q!("    stp             " "x14, x15, [" z_3!() "+ 16]"),
        Q!("    stp             " "x16, x17, [" z_3!() "+ 32]"),

        // Restore stack and registers

        Q!("    ldp             " "x19, x20, [sp, # (336 + 0)]"),
        Q!("    ldp             " "x21, x22, [sp, # (352 + 0)]"),
        Q!("    ldp             " "x23, x24, [sp, # (368 + 0)]"),
        Q!("    ldp             " "x25, x26, [sp, # (384 + 0)]"),
        Q!("    ldp             " "x27, x28, [sp, # (400 + 0)]"),
        Q!("    ldp             " "x29, x30, [sp, # (416 + 0)]"),
        Q!("    add             " "sp, sp, # (432 + 0)"),

        inout("x0") p3.as_mut_ptr() => _,
        inout("x1") p1.as_ptr() => _,
        inout("x2") p2.as_ptr() => _,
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
        out("x27") _,
        out("x28") _,
        out("x3") _,
        out("x30") _,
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
        p384_montjadd,
        &mut crate::low::abi::Aligned([0; 18]).0,
        &crate::low::abi::Aligned([0; 18]).0,
        &crate::low::abi::Aligned([0; 18]).0
    );
}
