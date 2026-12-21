// Ported from XKCP's KeccakP-1600-times4-SIMD256.c, by the Keccak team
// (Guido Bertoni, Joan Daemen, Michaël Peeters, Gilles Van Assche, and Ronny
// Van Keer), under CC0-1.0.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! SLH-DSA's one-block SHAKE256 hashes, four at once with AVX2.
//!
//! A port of XKCP's `KeccakP1600times4_PermuteAll_24rounds`, the permutation
//! the SPHINCS+ team's AVX2 build runs, each of the 25 vectors holding one
//! lane of all four states, which it builds straight from the inputs' words
//! and whose first 32 bytes it writes out by a 4x4 transpose in registers,
//! as the C's SHAKE does. The AVX2 copy runs its rounds in `permute`'s
//! assembly. The copy for AVX-512 VL, whose `vprolq` rotates in one
//! instruction and whose 32 registers hold the state with few spills, runs
//! them as intrinsics.
//!
//! It runs xors, and-nots, shifts, rotates, and byte shuffles, none of which
//! take time that depends on their values. `proofs/Rind/X86_64/Shake4xAvx2.lean`
//! proves both copies compute FIPS 202's SHAKE256.

use core::arch::x86_64::*;

use super::cpu::{HaveAvx2, HaveAvx512Vl};

/// SHAKE256 of four one-block inputs, each `inputs[j]`'s parts in turn, its
/// first 32 bytes to `out[j]`. Each part is a whole number of 64-bit words,
/// the four inputs' parts agree in length, and they total under the rate.
pub(crate) fn sha3_keccak4x_shake256<const P: usize>(
    _: HaveAvx2,
    inputs: &[[&[u8]; P]; 4],
    rc: &[u64; 24],
    out: &mut [[u8; 32]; 4],
) {
    match HaveAvx512Vl::check() {
        // SAFETY: the token proves AVX-512 F and VL, with AVX2.
        Some(_) => unsafe { shake256_vl(inputs, rc, out) },
        // SAFETY: the token proves AVX2.
        None => unsafe { shake256(inputs, out) },
    }
}

/// `sha3_keccak4x_shake256` with AVX2, whose rounds `permute` runs.
#[target_feature(enable = "avx2")]
fn shake256<const P: usize>(inputs: &[[&[u8]; P]; 4], out: &mut [[u8; 32]; 4]) {
    let mut a = load(inputs);
    #[cfg(all(rind_abi_check, rind_std))]
    // SAFETY: this function enables AVX2.
    unsafe {
        crate::low::abi::call!(unsafe permute, &mut a, &CONSTANTS);
    }
    #[cfg(not(all(rind_abi_check, rind_std)))]
    permute(&mut a, &CONSTANTS);
    finish([a[0], a[1], a[2], a[3]], out);
}

/// `sha3_keccak4x_shake256` with AVX-512 VL: the 24 rounds on the vectors,
/// two a step, from `a` into `e` and back, all twelve written out as XKCP's
/// C is, so the vectors stay in registers.
#[target_feature(enable = "avx2,avx512f,avx512vl")]
fn shake256_vl<const P: usize>(inputs: &[[&[u8]; P]; 4], rc: &[u64; 24], out: &mut [[u8; 32]; 4]) {
    let a = load(inputs);
    // Unrolled, as the translation `proofs/` reads takes no loop in a
    // function holding borrowed slices.
    let mut c = [
        x5(a[0], a[5], a[10], a[15], a[20]),
        x5(a[1], a[6], a[11], a[16], a[21]),
        x5(a[2], a[7], a[12], a[17], a[22]),
        x5(a[3], a[8], a[13], a[18], a[23]),
        x5(a[4], a[9], a[14], a[19], a[24]),
    ];
    let mut a = a;
    let mut e = [_mm256_setzero_si256(); 25];
    round_vl(&a, &mut e, &mut c, rc[0]);
    round_vl(&e, &mut a, &mut c, rc[1]);
    round_vl(&a, &mut e, &mut c, rc[2]);
    round_vl(&e, &mut a, &mut c, rc[3]);
    round_vl(&a, &mut e, &mut c, rc[4]);
    round_vl(&e, &mut a, &mut c, rc[5]);
    round_vl(&a, &mut e, &mut c, rc[6]);
    round_vl(&e, &mut a, &mut c, rc[7]);
    round_vl(&a, &mut e, &mut c, rc[8]);
    round_vl(&e, &mut a, &mut c, rc[9]);
    round_vl(&a, &mut e, &mut c, rc[10]);
    round_vl(&e, &mut a, &mut c, rc[11]);
    round_vl(&a, &mut e, &mut c, rc[12]);
    round_vl(&e, &mut a, &mut c, rc[13]);
    round_vl(&a, &mut e, &mut c, rc[14]);
    round_vl(&e, &mut a, &mut c, rc[15]);
    round_vl(&a, &mut e, &mut c, rc[16]);
    round_vl(&e, &mut a, &mut c, rc[17]);
    round_vl(&a, &mut e, &mut c, rc[18]);
    round_vl(&e, &mut a, &mut c, rc[19]);
    round_vl(&a, &mut e, &mut c, rc[20]);
    round_vl(&e, &mut a, &mut c, rc[21]);
    round_vl(&a, &mut e, &mut c, rc[22]);
    round_vl(&e, &mut a, &mut c, rc[23]);
    finish([a[0], a[1], a[2], a[3]], out);
}

/// The 25 vectors of the four states, built from the inputs' words as XKCP's
/// four-way SHAKE builds its states, as `absorb` says, then padded.
#[target_feature(enable = "avx2")]
#[inline]
#[expect(
    clippy::indexing_slicing,
    reason = "the four inputs' parts total under the rate, so w < RATE_WORDS"
)]
fn load<const P: usize>(inputs: &[[&[u8]; P]; 4]) -> [__m256i; 25] {
    // The rate's words, which `absorb` indexes at run time: the result,
    // which the rounds index by constants only, then stays in registers.
    let mut b = [_mm256_setzero_si256(); RATE_WORDS];
    let w = absorb(inputs, 0, &mut b, 0);
    // SHAKE's padding: its domain bits and first 1 after the input,
    // and the last bit of the rate.
    b[w] = _mm256_set1_epi64x(0x1F);
    b[RATE_WORDS - 1] = _mm256_xor_si256(b[RATE_WORDS - 1], _mm256_set1_epi64x(i64::MIN));
    let z = _mm256_setzero_si256();
    #[rustfmt::skip]
    let a = [
        b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7], b[8], b[9], b[10], b[11], b[12],
        b[13], b[14], b[15], b[16], z, z, z, z, z, z, z, z,
    ];
    a
}

/// Each state's first four lanes, the vectors `t`, to its digest in `out`:
/// transpose them into digests.
#[target_feature(enable = "avx2")]
#[inline]
fn finish(mut t: [__m256i; 4], out: &mut [[u8; 32]; 4]) {
    #[cfg(all(rind_abi_check, rind_std))]
    // SAFETY: the callers enable AVX2.
    unsafe {
        crate::low::abi::call!(unsafe transpose, &mut t);
    }
    #[cfg(not(all(rind_abi_check, rind_std)))]
    transpose(&mut t);
    store(&mut out[0], t[0]);
    store(&mut out[1], t[1]);
    store(&mut out[2], t[2]);
    store(&mut out[3], t[3]);
}

/// The byte shuffles rotating each lane left by 8 and by 56, as `rho8` and
/// `rho56`, then each round constant in all four elements: `permute` reads
/// the shuffles at its offsets 0 and 32 and round `r`'s constant at
/// `64 + 32r`.
#[rustfmt::skip]
static CONSTANTS: [u64; 104] = [
    0x0605040302010007, 0x0E0D0C0B0A09080F, 0x1615141312111017, 0x1E1D1C1B1A19181F,
    0x0007060504030201, 0x080F0E0D0C0B0A09, 0x1017161514131211, 0x181F1E1D1C1B1A19,
    0x0000000000000001, 0x0000000000000001, 0x0000000000000001, 0x0000000000000001,
    0x0000000000008082, 0x0000000000008082, 0x0000000000008082, 0x0000000000008082,
    0x800000000000808A, 0x800000000000808A, 0x800000000000808A, 0x800000000000808A,
    0x8000000080008000, 0x8000000080008000, 0x8000000080008000, 0x8000000080008000,
    0x000000000000808B, 0x000000000000808B, 0x000000000000808B, 0x000000000000808B,
    0x0000000080000001, 0x0000000080000001, 0x0000000080000001, 0x0000000080000001,
    0x8000000080008081, 0x8000000080008081, 0x8000000080008081, 0x8000000080008081,
    0x8000000000008009, 0x8000000000008009, 0x8000000000008009, 0x8000000000008009,
    0x000000000000008A, 0x000000000000008A, 0x000000000000008A, 0x000000000000008A,
    0x0000000000000088, 0x0000000000000088, 0x0000000000000088, 0x0000000000000088,
    0x0000000080008009, 0x0000000080008009, 0x0000000080008009, 0x0000000080008009,
    0x000000008000000A, 0x000000008000000A, 0x000000008000000A, 0x000000008000000A,
    0x000000008000808B, 0x000000008000808B, 0x000000008000808B, 0x000000008000808B,
    0x800000000000008B, 0x800000000000008B, 0x800000000000008B, 0x800000000000008B,
    0x8000000000008089, 0x8000000000008089, 0x8000000000008089, 0x8000000000008089,
    0x8000000000008003, 0x8000000000008003, 0x8000000000008003, 0x8000000000008003,
    0x8000000000008002, 0x8000000000008002, 0x8000000000008002, 0x8000000000008002,
    0x8000000000000080, 0x8000000000000080, 0x8000000000000080, 0x8000000000000080,
    0x000000000000800A, 0x000000000000800A, 0x000000000000800A, 0x000000000000800A,
    0x800000008000000A, 0x800000008000000A, 0x800000008000000A, 0x800000008000000A,
    0x8000000080008081, 0x8000000080008081, 0x8000000080008081, 0x8000000080008081,
    0x8000000000008080, 0x8000000000008080, 0x8000000000008080, 0x8000000000008080,
    0x0000000080000001, 0x0000000080000001, 0x0000000080000001, 0x0000000080000001,
    0x8000000080008008, 0x8000000080008008, 0x8000000080008008, 0x8000000080008008,
];

/// The 24 rounds on the 25 vectors in `a`, after which `a`'s first five
/// vectors are those of the permuted states; the rest are left as they were
/// two rounds before. `k` is `CONSTANTS`.
///
/// XKCP's rounds, in which round `r` reads the state at RDI and writes the
/// next at RSI, two buffers that alternate: `a` and 800 bytes of the stack,
/// so the 24th writes `a` again. YMM0–YMM4 hold θ's column parities
/// (`c`), YMM5–YMM9 its mixes (`d`), and YMM10–YMM14 a row's five lanes
/// after ρ and π (`b`). A round writes its first row while computing the
/// parities of the next, after which EAX counts the rounds left: the 24th
/// stops after its first row, which is all the digests read.
//
// `proofs/verified-garbage/RindIsa/X86_64/KeccakPermute.lean` builds the same
// instructions, `admin/prove lean` checks their bytes, and
// `proofs/Rind/X86_64/KeccakPermuteProof.lean` proves them.
#[target_feature(enable = "avx2")]
#[inline(never)]
fn permute(a: &mut [__m256i; 25], k: &[u64; 104]) {
    // SAFETY: AVX2 is enabled. The block reads the 800 bytes of `a`, the 832
    // of `k`, and writes `a` and the 800 it reserves below the stack pointer,
    // which it restores.
    unsafe {
        core::arch::asm!(
            "mov r11, rsp",
            "and rsp, -32",
            "sub rsp, 800",
            "mov rsi, rsp",
            "lea rdx, [r8 + 64]",
            "mov eax, 24",
            "vmovdqu ymm0, [rdi]",
            "vpxor ymm0, ymm0, [rdi + 160]",
            "vpxor ymm0, ymm0, [rdi + 320]",
            "vpxor ymm0, ymm0, [rdi + 480]",
            "vpxor ymm0, ymm0, [rdi + 640]",
            "vmovdqu ymm1, [rdi + 32]",
            "vpxor ymm1, ymm1, [rdi + 192]",
            "vpxor ymm1, ymm1, [rdi + 352]",
            "vpxor ymm1, ymm1, [rdi + 512]",
            "vpxor ymm1, ymm1, [rdi + 672]",
            "vmovdqu ymm2, [rdi + 64]",
            "vpxor ymm2, ymm2, [rdi + 224]",
            "vpxor ymm2, ymm2, [rdi + 384]",
            "vpxor ymm2, ymm2, [rdi + 544]",
            "vpxor ymm2, ymm2, [rdi + 704]",
            "vmovdqu ymm3, [rdi + 96]",
            "vpxor ymm3, ymm3, [rdi + 256]",
            "vpxor ymm3, ymm3, [rdi + 416]",
            "vpxor ymm3, ymm3, [rdi + 576]",
            "vpxor ymm3, ymm3, [rdi + 736]",
            "vmovdqu ymm4, [rdi + 128]",
            "vpxor ymm4, ymm4, [rdi + 288]",
            "vpxor ymm4, ymm4, [rdi + 448]",
            "vpxor ymm4, ymm4, [rdi + 608]",
            "vpxor ymm4, ymm4, [rdi + 768]",
            "jmp 3f",
            "2:",
            "vpxor ymm10, ymm8, [rdi + 96]",
            "vpsrlq ymm15, ymm10, 36",
            "vpsllq ymm10, ymm10, 28",
            "vpor ymm10, ymm10, ymm15",
            "vpxor ymm11, ymm9, [rdi + 288]",
            "vpsrlq ymm15, ymm11, 44",
            "vpsllq ymm11, ymm11, 20",
            "vpor ymm11, ymm11, ymm15",
            "vpxor ymm12, ymm5, [rdi + 320]",
            "vpsrlq ymm15, ymm12, 61",
            "vpsllq ymm12, ymm12, 3",
            "vpor ymm12, ymm12, ymm15",
            "vpxor ymm13, ymm6, [rdi + 512]",
            "vpsrlq ymm15, ymm13, 19",
            "vpsllq ymm13, ymm13, 45",
            "vpor ymm13, ymm13, ymm15",
            "vpxor ymm14, ymm7, [rdi + 704]",
            "vpsrlq ymm15, ymm14, 3",
            "vpsllq ymm14, ymm14, 61",
            "vpor ymm14, ymm14, ymm15",
            "vpandn ymm15, ymm11, ymm12",
            "vpxor ymm15, ymm15, ymm10",
            "vpxor ymm0, ymm0, ymm15",
            "vmovdqu [rsi + 160], ymm15",
            "vpandn ymm15, ymm12, ymm13",
            "vpxor ymm15, ymm15, ymm11",
            "vpxor ymm1, ymm1, ymm15",
            "vmovdqu [rsi + 192], ymm15",
            "vpandn ymm15, ymm13, ymm14",
            "vpxor ymm15, ymm15, ymm12",
            "vpxor ymm2, ymm2, ymm15",
            "vmovdqu [rsi + 224], ymm15",
            "vpandn ymm15, ymm14, ymm10",
            "vpxor ymm15, ymm15, ymm13",
            "vpxor ymm3, ymm3, ymm15",
            "vmovdqu [rsi + 256], ymm15",
            "vpandn ymm15, ymm10, ymm11",
            "vpxor ymm15, ymm15, ymm14",
            "vpxor ymm4, ymm4, ymm15",
            "vmovdqu [rsi + 288], ymm15",
            "vpxor ymm10, ymm6, [rdi + 32]",
            "vpsrlq ymm15, ymm10, 63",
            "vpsllq ymm10, ymm10, 1",
            "vpor ymm10, ymm10, ymm15",
            "vpxor ymm11, ymm7, [rdi + 224]",
            "vpsrlq ymm15, ymm11, 58",
            "vpsllq ymm11, ymm11, 6",
            "vpor ymm11, ymm11, ymm15",
            "vpxor ymm12, ymm8, [rdi + 416]",
            "vpsrlq ymm15, ymm12, 39",
            "vpsllq ymm12, ymm12, 25",
            "vpor ymm12, ymm12, ymm15",
            "vpxor ymm13, ymm9, [rdi + 608]",
            "vpshufb ymm13, ymm13, [r8]",
            "vpxor ymm14, ymm5, [rdi + 640]",
            "vpsrlq ymm15, ymm14, 46",
            "vpsllq ymm14, ymm14, 18",
            "vpor ymm14, ymm14, ymm15",
            "vpandn ymm15, ymm11, ymm12",
            "vpxor ymm15, ymm15, ymm10",
            "vpxor ymm0, ymm0, ymm15",
            "vmovdqu [rsi + 320], ymm15",
            "vpandn ymm15, ymm12, ymm13",
            "vpxor ymm15, ymm15, ymm11",
            "vpxor ymm1, ymm1, ymm15",
            "vmovdqu [rsi + 352], ymm15",
            "vpandn ymm15, ymm13, ymm14",
            "vpxor ymm15, ymm15, ymm12",
            "vpxor ymm2, ymm2, ymm15",
            "vmovdqu [rsi + 384], ymm15",
            "vpandn ymm15, ymm14, ymm10",
            "vpxor ymm15, ymm15, ymm13",
            "vpxor ymm3, ymm3, ymm15",
            "vmovdqu [rsi + 416], ymm15",
            "vpandn ymm15, ymm10, ymm11",
            "vpxor ymm15, ymm15, ymm14",
            "vpxor ymm4, ymm4, ymm15",
            "vmovdqu [rsi + 448], ymm15",
            "vpxor ymm10, ymm9, [rdi + 128]",
            "vpsrlq ymm15, ymm10, 37",
            "vpsllq ymm10, ymm10, 27",
            "vpor ymm10, ymm10, ymm15",
            "vpxor ymm11, ymm5, [rdi + 160]",
            "vpsrlq ymm15, ymm11, 28",
            "vpsllq ymm11, ymm11, 36",
            "vpor ymm11, ymm11, ymm15",
            "vpxor ymm12, ymm6, [rdi + 352]",
            "vpsrlq ymm15, ymm12, 54",
            "vpsllq ymm12, ymm12, 10",
            "vpor ymm12, ymm12, ymm15",
            "vpxor ymm13, ymm7, [rdi + 544]",
            "vpsrlq ymm15, ymm13, 49",
            "vpsllq ymm13, ymm13, 15",
            "vpor ymm13, ymm13, ymm15",
            "vpxor ymm14, ymm8, [rdi + 736]",
            "vpshufb ymm14, ymm14, [r8 + 32]",
            "vpandn ymm15, ymm11, ymm12",
            "vpxor ymm15, ymm15, ymm10",
            "vpxor ymm0, ymm0, ymm15",
            "vmovdqu [rsi + 480], ymm15",
            "vpandn ymm15, ymm12, ymm13",
            "vpxor ymm15, ymm15, ymm11",
            "vpxor ymm1, ymm1, ymm15",
            "vmovdqu [rsi + 512], ymm15",
            "vpandn ymm15, ymm13, ymm14",
            "vpxor ymm15, ymm15, ymm12",
            "vpxor ymm2, ymm2, ymm15",
            "vmovdqu [rsi + 544], ymm15",
            "vpandn ymm15, ymm14, ymm10",
            "vpxor ymm15, ymm15, ymm13",
            "vpxor ymm3, ymm3, ymm15",
            "vmovdqu [rsi + 576], ymm15",
            "vpandn ymm15, ymm10, ymm11",
            "vpxor ymm15, ymm15, ymm14",
            "vpxor ymm4, ymm4, ymm15",
            "vmovdqu [rsi + 608], ymm15",
            "vpxor ymm10, ymm7, [rdi + 64]",
            "vpsrlq ymm15, ymm10, 2",
            "vpsllq ymm10, ymm10, 62",
            "vpor ymm10, ymm10, ymm15",
            "vpxor ymm11, ymm8, [rdi + 256]",
            "vpsrlq ymm15, ymm11, 9",
            "vpsllq ymm11, ymm11, 55",
            "vpor ymm11, ymm11, ymm15",
            "vpxor ymm12, ymm9, [rdi + 448]",
            "vpsrlq ymm15, ymm12, 25",
            "vpsllq ymm12, ymm12, 39",
            "vpor ymm12, ymm12, ymm15",
            "vpxor ymm13, ymm5, [rdi + 480]",
            "vpsrlq ymm15, ymm13, 23",
            "vpsllq ymm13, ymm13, 41",
            "vpor ymm13, ymm13, ymm15",
            "vpxor ymm14, ymm6, [rdi + 672]",
            "vpsrlq ymm15, ymm14, 62",
            "vpsllq ymm14, ymm14, 2",
            "vpor ymm14, ymm14, ymm15",
            "vpandn ymm15, ymm11, ymm12",
            "vpxor ymm15, ymm15, ymm10",
            "vpxor ymm0, ymm0, ymm15",
            "vmovdqu [rsi + 640], ymm15",
            "vpandn ymm15, ymm12, ymm13",
            "vpxor ymm15, ymm15, ymm11",
            "vpxor ymm1, ymm1, ymm15",
            "vmovdqu [rsi + 672], ymm15",
            "vpandn ymm15, ymm13, ymm14",
            "vpxor ymm15, ymm15, ymm12",
            "vpxor ymm2, ymm2, ymm15",
            "vmovdqu [rsi + 704], ymm15",
            "vpandn ymm15, ymm14, ymm10",
            "vpxor ymm15, ymm15, ymm13",
            "vpxor ymm3, ymm3, ymm15",
            "vmovdqu [rsi + 736], ymm15",
            "vpandn ymm15, ymm10, ymm11",
            "vpxor ymm15, ymm15, ymm14",
            "vpxor ymm4, ymm4, ymm15",
            "vmovdqu [rsi + 768], ymm15",
            "xchg rdi, rsi",
            "add rdx, 32",
            "3:",
            "vpsrlq ymm15, ymm1, 63",
            "vpaddq ymm5, ymm1, ymm1",
            "vpor ymm5, ymm5, ymm15",
            "vpxor ymm5, ymm5, ymm4",
            "vpsrlq ymm15, ymm2, 63",
            "vpaddq ymm6, ymm2, ymm2",
            "vpor ymm6, ymm6, ymm15",
            "vpxor ymm6, ymm6, ymm0",
            "vpsrlq ymm15, ymm3, 63",
            "vpaddq ymm7, ymm3, ymm3",
            "vpor ymm7, ymm7, ymm15",
            "vpxor ymm7, ymm7, ymm1",
            "vpsrlq ymm15, ymm4, 63",
            "vpaddq ymm8, ymm4, ymm4",
            "vpor ymm8, ymm8, ymm15",
            "vpxor ymm8, ymm8, ymm2",
            "vpsrlq ymm15, ymm0, 63",
            "vpaddq ymm9, ymm0, ymm0",
            "vpor ymm9, ymm9, ymm15",
            "vpxor ymm9, ymm9, ymm3",
            "vpxor ymm10, ymm5, [rdi]",
            "vpxor ymm11, ymm6, [rdi + 192]",
            "vpsrlq ymm15, ymm11, 20",
            "vpsllq ymm11, ymm11, 44",
            "vpor ymm11, ymm11, ymm15",
            "vpxor ymm12, ymm7, [rdi + 384]",
            "vpsrlq ymm15, ymm12, 21",
            "vpsllq ymm12, ymm12, 43",
            "vpor ymm12, ymm12, ymm15",
            "vpxor ymm13, ymm8, [rdi + 576]",
            "vpsrlq ymm15, ymm13, 43",
            "vpsllq ymm13, ymm13, 21",
            "vpor ymm13, ymm13, ymm15",
            "vpxor ymm14, ymm9, [rdi + 768]",
            "vpsrlq ymm15, ymm14, 50",
            "vpsllq ymm14, ymm14, 14",
            "vpor ymm14, ymm14, ymm15",
            "vpandn ymm0, ymm11, ymm12",
            "vpxor ymm0, ymm0, ymm10",
            "vpxor ymm0, ymm0, [rdx]",
            "vmovdqu [rsi], ymm0",
            "vpandn ymm1, ymm12, ymm13",
            "vpxor ymm1, ymm1, ymm11",
            "vmovdqu [rsi + 32], ymm1",
            "vpandn ymm2, ymm13, ymm14",
            "vpxor ymm2, ymm2, ymm12",
            "vmovdqu [rsi + 64], ymm2",
            "vpandn ymm3, ymm14, ymm10",
            "vpxor ymm3, ymm3, ymm13",
            "vmovdqu [rsi + 96], ymm3",
            "vpandn ymm4, ymm10, ymm11",
            "vpxor ymm4, ymm4, ymm14",
            "vmovdqu [rsi + 128], ymm4",
            "sub eax, 1",
            "jnz 2b",
            "mov rsp, r11",
            inout("rdi") a.as_mut_ptr() => _,
            in("r8") k.as_ptr(),
            out("rax") _,
            out("rdx") _,
            out("rsi") _,
            out("r11") _,
            out("ymm0") _,
            out("ymm1") _,
            out("ymm2") _,
            out("ymm3") _,
            out("ymm4") _,
            out("ymm5") _,
            out("ymm6") _,
            out("ymm7") _,
            out("ymm8") _,
            out("ymm9") _,
            out("ymm10") _,
            out("ymm11") _,
            out("ymm12") _,
            out("ymm13") _,
            out("ymm14") _,
            out("ymm15") _,
        );
    }
}

/// One round from `a` into `e`, lane `x + 5y` at index `x + 5y`, given θ's
/// column parities `c` of `a`, which it replaces with those of `e`. Written
/// out one row of `e` at a time, as XKCP's `thetaRhoPiChiIotaPrepareTheta`,
/// so few vectors are live at once: θ's mix `d`; then for each row, the five
/// lanes π moves there, each rotated by ρ's offset from FIPS 202, and χ
/// across them, with ι on the first. Closures and loops would hide the
/// target features or the constant rotations from the compiler, so nothing
/// here is either.
#[target_feature(enable = "avx2,avx512f,avx512vl")]
#[inline]
#[rustfmt::skip]
fn round_vl(a: &[__m256i; 25], e: &mut [__m256i; 25], c: &mut [__m256i; 5], rc: u64) {
        let (rho8, rho56) = (rho8(), rho56());
        let d0 = _mm256_xor_si256(c[4], rol_vl::<1, 63>(c[1]));
        let d1 = _mm256_xor_si256(c[0], rol_vl::<1, 63>(c[2]));
        let d2 = _mm256_xor_si256(c[1], rol_vl::<1, 63>(c[3]));
        let d3 = _mm256_xor_si256(c[2], rol_vl::<1, 63>(c[4]));
        let d4 = _mm256_xor_si256(c[3], rol_vl::<1, 63>(c[0]));
        *c = [_mm256_setzero_si256(); 5];
        let b0 = _mm256_xor_si256(a[0], d0);
        let b1 = rol_vl::<44, 20>(_mm256_xor_si256(a[6], d1));
        let b2 = rol_vl::<43, 21>(_mm256_xor_si256(a[12], d2));
        let b3 = rol_vl::<21, 43>(_mm256_xor_si256(a[18], d3));
        let b4 = rol_vl::<14, 50>(_mm256_xor_si256(a[24], d4));
        e[0] = _mm256_xor_si256(b0, _mm256_andnot_si256(b1, b2));
        e[0] = _mm256_xor_si256(e[0], _mm256_set1_epi64x(rc as i64));
        c[0] = _mm256_xor_si256(c[0], e[0]);
        e[1] = _mm256_xor_si256(b1, _mm256_andnot_si256(b2, b3));
        c[1] = _mm256_xor_si256(c[1], e[1]);
        e[2] = _mm256_xor_si256(b2, _mm256_andnot_si256(b3, b4));
        c[2] = _mm256_xor_si256(c[2], e[2]);
        e[3] = _mm256_xor_si256(b3, _mm256_andnot_si256(b4, b0));
        c[3] = _mm256_xor_si256(c[3], e[3]);
        e[4] = _mm256_xor_si256(b4, _mm256_andnot_si256(b0, b1));
        c[4] = _mm256_xor_si256(c[4], e[4]);
        let b0 = rol_vl::<28, 36>(_mm256_xor_si256(a[3], d3));
        let b1 = rol_vl::<20, 44>(_mm256_xor_si256(a[9], d4));
        let b2 = rol_vl::<3, 61>(_mm256_xor_si256(a[10], d0));
        let b3 = rol_vl::<45, 19>(_mm256_xor_si256(a[16], d1));
        let b4 = rol_vl::<61, 3>(_mm256_xor_si256(a[22], d2));
        e[5] = _mm256_xor_si256(b0, _mm256_andnot_si256(b1, b2));
        c[0] = _mm256_xor_si256(c[0], e[5]);
        e[6] = _mm256_xor_si256(b1, _mm256_andnot_si256(b2, b3));
        c[1] = _mm256_xor_si256(c[1], e[6]);
        e[7] = _mm256_xor_si256(b2, _mm256_andnot_si256(b3, b4));
        c[2] = _mm256_xor_si256(c[2], e[7]);
        e[8] = _mm256_xor_si256(b3, _mm256_andnot_si256(b4, b0));
        c[3] = _mm256_xor_si256(c[3], e[8]);
        e[9] = _mm256_xor_si256(b4, _mm256_andnot_si256(b0, b1));
        c[4] = _mm256_xor_si256(c[4], e[9]);
        let b0 = rol_vl::<1, 63>(_mm256_xor_si256(a[1], d1));
        let b1 = rol_vl::<6, 58>(_mm256_xor_si256(a[7], d2));
        let b2 = rol_vl::<25, 39>(_mm256_xor_si256(a[13], d3));
        let b3 = _mm256_shuffle_epi8(_mm256_xor_si256(a[19], d4), rho8);
        let b4 = rol_vl::<18, 46>(_mm256_xor_si256(a[20], d0));
        e[10] = _mm256_xor_si256(b0, _mm256_andnot_si256(b1, b2));
        c[0] = _mm256_xor_si256(c[0], e[10]);
        e[11] = _mm256_xor_si256(b1, _mm256_andnot_si256(b2, b3));
        c[1] = _mm256_xor_si256(c[1], e[11]);
        e[12] = _mm256_xor_si256(b2, _mm256_andnot_si256(b3, b4));
        c[2] = _mm256_xor_si256(c[2], e[12]);
        e[13] = _mm256_xor_si256(b3, _mm256_andnot_si256(b4, b0));
        c[3] = _mm256_xor_si256(c[3], e[13]);
        e[14] = _mm256_xor_si256(b4, _mm256_andnot_si256(b0, b1));
        c[4] = _mm256_xor_si256(c[4], e[14]);
        let b0 = rol_vl::<27, 37>(_mm256_xor_si256(a[4], d4));
        let b1 = rol_vl::<36, 28>(_mm256_xor_si256(a[5], d0));
        let b2 = rol_vl::<10, 54>(_mm256_xor_si256(a[11], d1));
        let b3 = rol_vl::<15, 49>(_mm256_xor_si256(a[17], d2));
        let b4 = _mm256_shuffle_epi8(_mm256_xor_si256(a[23], d3), rho56);
        e[15] = _mm256_xor_si256(b0, _mm256_andnot_si256(b1, b2));
        c[0] = _mm256_xor_si256(c[0], e[15]);
        e[16] = _mm256_xor_si256(b1, _mm256_andnot_si256(b2, b3));
        c[1] = _mm256_xor_si256(c[1], e[16]);
        e[17] = _mm256_xor_si256(b2, _mm256_andnot_si256(b3, b4));
        c[2] = _mm256_xor_si256(c[2], e[17]);
        e[18] = _mm256_xor_si256(b3, _mm256_andnot_si256(b4, b0));
        c[3] = _mm256_xor_si256(c[3], e[18]);
        e[19] = _mm256_xor_si256(b4, _mm256_andnot_si256(b0, b1));
        c[4] = _mm256_xor_si256(c[4], e[19]);
        let b0 = rol_vl::<62, 2>(_mm256_xor_si256(a[2], d2));
        let b1 = rol_vl::<55, 9>(_mm256_xor_si256(a[8], d3));
        let b2 = rol_vl::<39, 25>(_mm256_xor_si256(a[14], d4));
        let b3 = rol_vl::<41, 23>(_mm256_xor_si256(a[15], d0));
        let b4 = rol_vl::<2, 62>(_mm256_xor_si256(a[21], d1));
        e[20] = _mm256_xor_si256(b0, _mm256_andnot_si256(b1, b2));
        c[0] = _mm256_xor_si256(c[0], e[20]);
        e[21] = _mm256_xor_si256(b1, _mm256_andnot_si256(b2, b3));
        c[1] = _mm256_xor_si256(c[1], e[21]);
        e[22] = _mm256_xor_si256(b2, _mm256_andnot_si256(b3, b4));
        c[2] = _mm256_xor_si256(c[2], e[22]);
        e[23] = _mm256_xor_si256(b3, _mm256_andnot_si256(b4, b0));
        c[3] = _mm256_xor_si256(c[3], e[23]);
        e[24] = _mm256_xor_si256(b4, _mm256_andnot_si256(b0, b1));
        c[4] = _mm256_xor_si256(c[4], e[24]);
}

/// SHAKE256's rate in 64-bit words.
const RATE_WORDS: usize = 17;

/// Absorbs parts `p` onward of the four inputs into `b` from word `w`, and
/// returns the word after them.
//
// Recursive rather than a loop, which the translation `proofs/` reads takes
// in no function holding the inputs' borrowed slices; LLVM makes it a loop.
#[target_feature(enable = "avx2")]
#[inline]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "p < P, and p + 1 <= P"
)]
fn absorb<const P: usize>(
    inputs: &[[&[u8]; P]; 4],
    p: usize,
    b: &mut [__m256i; RATE_WORDS],
    w: usize,
) -> usize {
    if p < P {
        let w = part(b, w, inputs[0][p], inputs[1][p], inputs[2][p], inputs[3][p]);
        absorb(inputs, p + 1, b, w)
    } else {
        w
    }
}

/// Pack one 64-bit word from each input per vector, returning the next
/// free word. This also covers repeated input slices and short parts.
#[target_feature(enable = "avx2")]
#[inline]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "the four parts agree in length, and with those before them total under the rate, so w + k < RATE_WORDS"
)]
fn part(
    b: &mut [__m256i; RATE_WORDS],
    w: usize,
    p0: &[u8],
    p1: &[u8],
    p2: &[u8],
    p3: &[u8],
) -> usize {
    let n = p0.len() / 8;
    let l0 = &p0.as_chunks::<8>().0[..n];
    let l1 = &p1.as_chunks::<8>().0[..n];
    let l2 = &p2.as_chunks::<8>().0[..n];
    let l3 = &p3.as_chunks::<8>().0[..n];
    let mut k = 0;
    while k < n {
        b[w + k] = _mm256_set_epi64x(
            i64::from_le_bytes(l3[k]),
            i64::from_le_bytes(l2[k]),
            i64::from_le_bytes(l1[k]),
            i64::from_le_bytes(l0[k]),
        );
        k += 1;
    }
    w + n
}

/// Writes `v`'s four 64-bit elements to `out`, element 0 first.
//
// The one store through a pointer, which `proofs/` models by hand; the
// eight-way `sha3_keccak8_f1600::shake256` stores its digests through it too.
#[target_feature(enable = "avx2")]
#[inline]
pub(super) fn store(out: &mut [u8; 32], v: __m256i) {
    // SAFETY: `out` is 32 bytes, the width of one `__m256i`.
    unsafe { _mm256_storeu_si256(out.as_mut_ptr().cast(), v) }
}

/// Transpose four vectors of four 64-bit words in place.
#[target_feature(enable = "avx2")]
#[inline(never)]
fn transpose(v: &mut [__m256i; 4]) {
    let [mut a, mut b, mut c, mut d] = *v;
    // SAFETY: AVX2 is enabled, and the block only operates on the declared registers.
    unsafe {
        core::arch::asm!(
            "vpunpcklqdq ymm4, ymm0, ymm1",
            "vpunpckhqdq ymm5, ymm0, ymm1",
            "vpunpcklqdq ymm6, ymm2, ymm3",
            "vpunpckhqdq ymm7, ymm2, ymm3",
            "vperm2i128 ymm0, ymm4, ymm6, 0x20",
            "vperm2i128 ymm1, ymm5, ymm7, 0x20",
            "vperm2i128 ymm2, ymm4, ymm6, 0x31",
            "vperm2i128 ymm3, ymm5, ymm7, 0x31",
            inout("ymm0") a,
            inout("ymm1") b,
            inout("ymm2") c,
            inout("ymm3") d,
            out("ymm4") _,
            out("ymm5") _,
            out("ymm6") _,
            out("ymm7") _,
            options(pure, nomem, nostack, preserves_flags),
        );
    }
    *v = [a, b, c, d];
}

/// The xor of five vectors.
#[target_feature(enable = "avx2")]
#[inline]
fn x5(a: __m256i, b: __m256i, c: __m256i, d: __m256i, e: __m256i) -> __m256i {
    _mm256_xor_si256(
        _mm256_xor_si256(_mm256_xor_si256(a, b), _mm256_xor_si256(c, d)),
        e,
    )
}

/// Each lane rotated left by `L` in AVX-512 VL's one `vprolq`; `R`, `64 - L`, is unused.
#[target_feature(enable = "avx2,avx512f,avx512vl")]
#[inline]
fn rol_vl<const L: i32, const R: i32>(v: __m256i) -> __m256i {
    _mm256_rol_epi64::<L>(v)
}

/// The byte shuffle rotating each lane left by 8, which XKCP uses in place
/// of two shifts.
#[target_feature(enable = "avx2")]
#[inline]
fn rho8() -> __m256i {
    _mm256_set_epi64x(
        0x1E1D1C1B1A19181F,
        0x1615141312111017,
        0x0E0D0C0B0A09080F,
        0x0605040302010007,
    )
}

/// The byte shuffle rotating each lane left by 56.
#[target_feature(enable = "avx2")]
#[inline]
fn rho56() -> __m256i {
    _mm256_set_epi64x(
        0x181F1E1D1C1B1A19,
        0x1017161514131211,
        0x080F0E0D0C0B0A09,
        0x0007060504030201,
    )
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod test;
