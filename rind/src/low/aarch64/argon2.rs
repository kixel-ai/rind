// Copyright (c) 2013-2026 Frank Denis
// SPDX-License-Identifier: ISC
//
// Ported from libsodium's NEON Argon2 fill (blamka-round-neon.h and
// argon2-fill-block-neon.c), which ports the Argon2 reference implementation's SSSE3
// rounds, Copyright 2015 Daniel Dinu, Dmitry Khovratovich, Jean-Philippe
// Aumasson, and Samuel Neves, under CC0-1.0.

//! Argon2's compression function G on NEON.
//!
//! Each pass handles two lines together. SHA3 keeps both in SIMD registers.
//! NEON runs the second on the integer units alongside the first.
//! The first KiB on the stack holds permuted rows, the second the
//! feed-forward words. Only the public output mode selects a memory path.

use core::mem::MaybeUninit;

use super::cpu::HaveSha3;
use crate::low::generic::argon2::{Argon2Block, Argon2Out};

/// Argon2's compression function, as `low::generic::argon2` defines it, on
/// the fastest code this CPU runs.
#[derive(Clone, Copy)]
pub(crate) enum Argon2Kernel {
    Sha3(HaveSha3),
    Neon,
}

impl Argon2Kernel {
    /// The fastest G this CPU runs, picked once so no block checks again.
    pub(crate) fn new() -> Self {
        match HaveSha3::check_fast() {
            Some(token) => Self::Sha3(token),
            None => Self::Neon,
        }
    }

    /// Writes G(`x`, `y`) to `out`.
    #[inline(always)]
    pub(in crate::low) fn compress(self, x: &Argon2Block, y: &Argon2Block, out: Argon2Out<'_>) {
        // SAFETY: the token proves SHA3 and this backend requires NEON.
        unsafe {
            match (self, out) {
                (Self::Sha3(_), Argon2Out::Set(out)) => sha3_set(x, y, out),
                (Self::Sha3(_), Argon2Out::Xor(out)) => sha3_xor(x, y, out),
                (Self::Neon, Argon2Out::Set(out)) => neon_set(x, y, out),
                (Self::Neon, Argon2Out::Xor(out)) => neon_xor(x, y, out),
            }
        }
    }

    /// Fetches `block`'s 16 cache lines toward L1, whatever its kernel.
    #[inline(always)]
    pub(in crate::low) fn prefetch(self, block: *const Argon2Block) {
        prefetch_block(block);
    }
}

/// Fetches `block`'s 16 cache lines toward L1 with `prfm pldl1keep`.
#[inline(always)]
fn prefetch_block(block: *const Argon2Block) {
    for offset in (0..size_of::<Argon2Block>()).step_by(64) {
        // SAFETY: a prefetch never faults and is not architecturally
        // visible, whatever the address.
        unsafe {
            core::arch::asm!(
                "prfm pldl1keep, [{ptr}]",
                ptr = in(reg) block.cast::<u8>().wrapping_add(offset),
                options(readonly, nostack, preserves_flags)
            )
        };
    }
}

// Rust supplies the platform symbol spelling and the C calling convention.
// SHA3 folds XOR and rotation into XAR. NEON uses shifts within 64-bit
// lanes and saves x19–x28 for the parallel scalar line, skipping x18
// because the platform may reserve it.
macro_rules! kernel {
    ($name:ident, $set:ident, $xor:ident, $sha3:literal) => {
        /// Writes G(`x`, `y`) to `out`.
        ///
        /// # Safety
        /// The CPU must have SHA3 if the kernel uses it.
        unsafe fn $set(x: &Argon2Block, y: &Argon2Block, out: &mut MaybeUninit<Argon2Block>) {
            // SAFETY: the caller checked the CPU. Each pointer names a whole
            // block, and with 0 the routine writes `out` without reading it.
            unsafe { asm_call!(unsafe extern "C" $name(out.as_mut_ptr(), x, y, 0)) }
        }

        /// XORs G(`x`, `y`) into `out`.
        ///
        /// # Safety
        /// The CPU must have SHA3 if the kernel uses it.
        unsafe fn $xor(x: &Argon2Block, y: &Argon2Block, out: &mut Argon2Block) {
            // SAFETY: the caller checked the CPU, and each pointer names a
            // whole block.
            unsafe { asm_call!(unsafe extern "C" $name(out, x, y, 1)) }
        }

        #[unsafe(naked)]
        unsafe extern "C" fn $name(
            dst: *mut Argon2Block,
            x: *const Argon2Block,
            y: *const Argon2Block,
            xor_dst: usize,
        ) {
            core::arch::naked_asm!(
                r#"
.if {sha3}
    .arch_extension sha3
.endif
// Pack the low halves of four words, then widen both products.
// BlaMka(a,b) = a + b + 2 * low32(a) * low32(b) mod 2^64.
.macro arg_mix a,b,c,d
    uzp1 v24.4s, \a\().4s, \b\().4s
    uzp1 v25.4s, \c\().4s, \d\().4s
.if {sha3}
    mov v26.16b, \c\().16b
    mov v27.16b, \d\().16b
    umlal \a\().2d, v24.2s, v25.2s
    umlal2 \b\().2d, v24.4s, v25.4s
    umlal v26.2d, v24.2s, v25.2s
    umlal2 v27.2d, v24.4s, v25.4s
.else
    umull v26.2d, v24.2s, v25.2s
    umull2 v27.2d, v24.4s, v25.4s
    add \a\().2d, \a\().2d, \c\().2d
    add \b\().2d, \b\().2d, \d\().2d
    add v26.2d, v26.2d, v26.2d
    add v27.2d, v27.2d, v27.2d
.endif
    add \a\().2d, \a\().2d, v26.2d
    add \b\().2d, \b\().2d, v27.2d
.endm
.macro arg_rot d,a,n
.if {sha3}
    xar \d\().2d, \d\().2d, \a\().2d, #\n
.else
    eor v28.16b, \d\().16b, \a\().16b
.if \n == 32
    rev64 \d\().4s, v28.4s
.else
    shl \d\().2d, v28.2d, #(64-\n)
    sri \d\().2d, v28.2d, #\n
.endif
.endif
.endm
// Four independent GB steps on x8–x17 and x19–x24. The caller
// rotates register arguments for the diagonals.
.macro arg_scalar a,b,c,d,e,f,g,h,i,j,k,l,n
    umull x25, w\a, w\e
    umull x26, w\b, w\f
    umull x27, w\c, w\g
    umull x28, w\d, w\h
    add x\a, x\a, x\e
    add x\b, x\b, x\f
    add x\c, x\c, x\g
    add x\d, x\d, x\h
    add x\a, x\a, x25, lsl #1
    add x\b, x\b, x26, lsl #1
    add x\c, x\c, x27, lsl #1
    add x\d, x\d, x28, lsl #1
    eor x\i, x\i, x\a
    eor x\j, x\j, x\b
    eor x\k, x\k, x\c
    eor x\l, x\l, x\d
    ror x\i, x\i, #\n
    ror x\j, x\j, #\n
    ror x\k, x\k, #\n
    ror x\l, x\l, #\n
.endm
.macro arg_half c,d,g,h,r,s
    arg_mix v0,v1,v2,v3
.if {sha3}
    arg_mix v16,v17,v18,v19
.else
.ifc \c,v4
    arg_scalar 8,9,10,11,12,13,14,15,21,22,23,24,\r
.else
    arg_scalar 8,9,10,11,13,14,15,12,24,21,22,23,\r
.endif
.endif
    arg_rot v6,v0,\r
    arg_rot v7,v1,\r
.if {sha3}
    arg_rot v22,v16,\r
    arg_rot v23,v17,\r
.endif
    arg_mix \c,\d,v6,v7
.if {sha3}
    arg_mix \g,\h,v22,v23
.else
.ifc \c,v4
    arg_scalar 16,17,19,20,21,22,23,24,12,13,14,15,\s
.else
    arg_scalar 19,20,16,17,24,21,22,23,13,14,15,12,\s
.endif
.endif
    arg_rot v2,\c,\s
    arg_rot v3,\d,\s
.if {sha3}
    arg_rot v18,\g,\s
    arg_rot v19,\h,\s
.endif
.endm
.macro arg_left a,b
    ext v29.16b, \a\().16b, \b\().16b, #8
    ext \b\().16b, \b\().16b, \a\().16b, #8
    mov \a\().16b, v29.16b
.endm
.macro arg_right a,b
    ext v29.16b, \b\().16b, \a\().16b, #8
    ext \b\().16b, \a\().16b, \b\().16b, #8
    mov \a\().16b, v29.16b
.endm
.macro arg_round
    arg_half v4,v5,v20,v21,32,24
    arg_half v4,v5,v20,v21,16,63
    arg_left v2,v3
.if {sha3}
    arg_left v18,v19
.endif
    arg_right v6,v7
.if {sha3}
    arg_right v22,v23
.endif
    arg_half v5,v4,v21,v20,32,24
    arg_half v5,v4,v21,v20,16,63
    arg_left v6,v7
.if {sha3}
    arg_left v22,v23
.endif
    arg_right v2,v3
.if {sha3}
    arg_right v18,v19
.endif
.endm
.macro arg_sread a,b,i
    ldp x\a, x\b, [x1, #\i]
    ldp x25, x26, [x2, #\i]
    eor x\a, x\a, x25
    eor x\b, x\b, x26
.endm
.macro arg_sfeed a,b,src,dst,i
    ldp x25, x26, [\src, #\i]
    eor x25, x\a, x25
    eor x26, x\b, x26
    stp x25, x26, [\dst, #\i]
.endm
.macro arg_out q,a,b,i
    ldr q24, [x5, #\i]
    ldr x25, [x5, #(\i+16)]
    ldr x26, [x5, #(\i+24)]
    eor v24.16b, v\q\().16b, v24.16b
    eor x25, x\a, x25
    eor x26, x\b, x26
    str q24, [x0, #\i]
    str x25, [x0, #(\i+16)]
    str x26, [x0, #(\i+24)]
.endm
.macro arg_read a,b,i
    ldp q\a, q\b, [x1, #\i]
    ldp q24, q25, [x2, #\i]
    eor v\a\().16b, v\a\().16b, v24.16b
    eor v\b\().16b, v\b\().16b, v25.16b
.endm
.macro arg_save a,b,i
    ldp q24, q25, [x6, #\i]
    eor v24.16b, v\a\().16b, v24.16b
    eor v25.16b, v\b\().16b, v25.16b
    stp q24, q25, [x5, #\i]
.endm
.macro arg_store base
    stp q0, q1, [\base, #0]
    stp q2, q3, [\base, #32]
    stp q4, q5, [\base, #64]
    stp q6, q7, [\base, #96]
.if {sha3}
    stp q16, q17, [\base, #128]
    stp q18, q19, [\base, #160]
    stp q20, q21, [\base, #192]
    stp q22, q23, [\base, #224]
.else
    stp x8, x9, [\base, #128]
    stp x10, x11, [\base, #144]
    stp x12, x13, [\base, #160]
    stp x14, x15, [\base, #176]
    stp x16, x17, [\base, #192]
    stp x19, x20, [\base, #208]
    stp x21, x22, [\base, #224]
    stp x23, x24, [\base, #240]
.endif
.endm
.macro arg_emit a,b,i
    ldp q24, q25, [x5, #\i]
    eor v24.16b, v\a\().16b, v24.16b
    eor v25.16b, v\b\().16b, v25.16b
    stp q24, q25, [x0, #\i]
.endm
.if !{sha3}
    sub sp, sp, #80
    mov x7, sp
    stp x19, x20, [x7, #0]
    stp x21, x22, [x7, #16]
    stp x23, x24, [x7, #32]
    stp x25, x26, [x7, #48]
    stp x27, x28, [x7, #64]
.endif
    sub sp, sp, #2048
    mov x4, sp
    add x5, sp, #1024
    mov x6, x0
    mov x7, #4
2:
    arg_read 0,1,0
    arg_read 2,3,32
    arg_read 4,5,64
    arg_read 6,7,96
.if {sha3}
    arg_read 16,17,128
    arg_read 18,19,160
    arg_read 20,21,192
    arg_read 22,23,224
.else
    arg_sread 8,9,128
    arg_sread 10,11,144
    arg_sread 12,13,160
    arg_sread 14,15,176
    arg_sread 16,17,192
    arg_sread 19,20,208
    arg_sread 21,22,224
    arg_sread 23,24,240
.endif
    cbnz x3, 3f
    arg_store x5
    b 4f
3:
    arg_save 0,1,0
    arg_save 2,3,32
    arg_save 4,5,64
    arg_save 6,7,96
.if {sha3}
    arg_save 16,17,128
    arg_save 18,19,160
    arg_save 20,21,192
    arg_save 22,23,224
.else
    arg_sfeed 8,9,x6,x5,128
    arg_sfeed 10,11,x6,x5,144
    arg_sfeed 12,13,x6,x5,160
    arg_sfeed 14,15,x6,x5,176
    arg_sfeed 16,17,x6,x5,192
    arg_sfeed 19,20,x6,x5,208
    arg_sfeed 21,22,x6,x5,224
    arg_sfeed 23,24,x6,x5,240
.endif
4:
    arg_round
    arg_store x4
    add x1, x1, #256
    add x2, x2, #256
    add x4, x4, #256
    add x5, x5, #256
    add x6, x6, #256
    subs x7, x7, #1
    b.ne 2b
    mov x4, sp
    add x5, sp, #1024
    mov x7, #4
5:
.if {sha3}
    ldp q0, q16, [x4, #0]
    ldp q1, q17, [x4, #128]
    ldp q2, q18, [x4, #256]
    ldp q3, q19, [x4, #384]
    ldp q4, q20, [x4, #512]
    ldp q5, q21, [x4, #640]
    ldp q6, q22, [x4, #768]
    ldp q7, q23, [x4, #896]
.else
    ldr q0, [x4, #0]
    ldr x8, [x4, #16]
    ldr x9, [x4, #24]
    ldr q1, [x4, #128]
    ldr x10, [x4, #144]
    ldr x11, [x4, #152]
    ldr q2, [x4, #256]
    ldr x12, [x4, #272]
    ldr x13, [x4, #280]
    ldr q3, [x4, #384]
    ldr x14, [x4, #400]
    ldr x15, [x4, #408]
    ldr q4, [x4, #512]
    ldr x16, [x4, #528]
    ldr x17, [x4, #536]
    ldr q5, [x4, #640]
    ldr x19, [x4, #656]
    ldr x20, [x4, #664]
    ldr q6, [x4, #768]
    ldr x21, [x4, #784]
    ldr x22, [x4, #792]
    ldr q7, [x4, #896]
    ldr x23, [x4, #912]
    ldr x24, [x4, #920]
.endif
    arg_round
.if {sha3}
    arg_emit 0,16,0
    arg_emit 1,17,128
    arg_emit 2,18,256
    arg_emit 3,19,384
    arg_emit 4,20,512
    arg_emit 5,21,640
    arg_emit 6,22,768
    arg_emit 7,23,896
.else
    arg_out 0,8,9,0
    arg_out 1,10,11,128
    arg_out 2,12,13,256
    arg_out 3,14,15,384
    arg_out 4,16,17,512
    arg_out 5,19,20,640
    arg_out 6,21,22,768
    arg_out 7,23,24,896
.endif
    add x4, x4, #32
    add x5, x5, #32
    add x0, x0, #32
    subs x7, x7, #1
    b.ne 5b
    add sp, sp, #2048
.if !{sha3}
    mov x7, sp
    ldp x19, x20, [x7, #0]
    ldp x21, x22, [x7, #16]
    ldp x23, x24, [x7, #32]
    ldp x25, x26, [x7, #48]
    ldp x27, x28, [x7, #64]
    add sp, sp, #80
.endif
    ret
.if {sha3}
    .arch_extension nosha3
.endif
.purgem arg_out
.purgem arg_sfeed
.purgem arg_sread
.purgem arg_scalar
.purgem arg_mix
.purgem arg_rot
.purgem arg_half
.purgem arg_left
.purgem arg_right
.purgem arg_round
.purgem arg_read
.purgem arg_save
.purgem arg_store
.purgem arg_emit
"#,
                sha3 = const $sha3,
            );
        }
    };
}

kernel!(neon, neon_set, neon_xor, 0);
kernel!(sha3, sha3_set, sha3_xor, 1);

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    #[cfg(all(rind_abi_check, rind_std))]
    use crate::low::abi::call;
    use crate::low::generic::argon2::assert_matches_portable;

    #[cfg(all(rind_abi_check, rind_std))]
    #[test]
    fn abi() {
        let block = Argon2Block::ZERO;
        call!(prefetch_block, &raw const block);
    }

    #[test]
    fn neon_matches_portable() {
        assert_matches_portable(|x, y, out| Argon2Kernel::Neon.compress(x, y, out));
    }

    #[test]
    fn sha3_matches_portable() {
        let Some(token) = HaveSha3::check() else {
            return;
        };
        assert_matches_portable(|x, y, out| Argon2Kernel::Sha3(token).compress(x, y, out));
    }

    // `admin/ct-qemu` traces both fills where the host's valgrind cannot run
    // the binary. The loads and stores cover the whole block, whichever words
    // it holds.
    #[test]
    #[ignore = "admin/ct-qemu runs it under qemu"]
    fn ct_qemu_argon2() {
        use crate::low::ct_qemu;

        let seed = ct_qemu::seed();
        let mut x = Argon2Block::ZERO;
        let mut y = Argon2Block::ZERO;
        let mut next = Argon2Block::ZERO;
        for i in 0..128 {
            x.0[i] = seed.wrapping_mul(i as u64 + 1);
            y.0[i] = seed.rotate_left(17).wrapping_mul(i as u64 + 3);
            next.0[i] = seed.wrapping_add(i as u64);
        }
        let word = ct_qemu::traced(|| {
            Argon2Kernel::Neon.compress(&x, &y, Argon2Out::Xor(&mut next));
            if let Some(token) = HaveSha3::check() {
                Argon2Kernel::Sha3(token).compress(&x, &y, Argon2Out::Xor(&mut next));
            }
            next.0[0]
        });
        core::hint::black_box(word);
    }
}
