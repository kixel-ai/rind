// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::arch::asm;

// The SHA extensions' routines are `asm!` blocks with fixed registers, so
// that the bytes rind runs are those a Lean proof can verify directly. Each
// block reads the byte-reverse shuffle mask from `BYTE_REVERSE` through rcx,
// not at a relocation, which the block's bytes alone could not resolve. Out
// of line, so each block is in rind's build once.

/// Compresses `blocks`.
#[inline(never)]
pub(in crate::low) fn sha1_compress_blocks_shaext(
    state: &mut [u32; 5],
    blocks: &[u8],
    _token: super::cpu::HaveSha1,
) {
    assert!(blocks.len().is_multiple_of(64));
    // SAFETY: `_token` proves the caller checked the `sha`, `ssse3`, and
    // `sse4.1` features. The block reads `state`, `blocks.len() / 64` blocks
    // from `blocks`, and `BYTE_REVERSE`, and writes `state`.
    unsafe {
        asm!(
            "test %rdx, %rdx",
            "je 3f",
            // ABCD with A in the top lane of xmm0, and E in the top lane of
            // xmm1.
            "movdqu (%rdi), %xmm0",
            "pshufd $27, %xmm0, %xmm0",
            "movd 16(%rdi), %xmm1",
            "pslldq $12, %xmm1",
            "movdqa (%rcx), %xmm2",
            "2:",
            "movdqu (%rsi), %xmm3",
            "movdqu 16(%rsi), %xmm4",
            "movdqu 32(%rsi), %xmm5",
            "movdqu 48(%rsi), %xmm6",
            "add $64, %rsi",
            rounds!(),
            "sub $1, %rdx",
            "jne 2b",
            "pshufd $27, %xmm0, %xmm0",
            "movdqu %xmm0, (%rdi)",
            "pextrd $3, %xmm1, 16(%rdi)",
            "3:",
            in("rdi") state.as_mut_ptr(),
            inout("rsi") blocks.as_ptr() => _,
            inout("rdx") blocks.len() / 64 => _,
            in("rcx") BYTE_REVERSE.0.as_ptr(),
            out("xmm0") _, out("xmm1") _, out("xmm2") _, out("xmm3") _,
            out("xmm4") _, out("xmm5") _, out("xmm6") _, out("xmm7") _,
            out("xmm8") _, out("xmm9") _,
            options(att_syntax, nostack),
        );
    }
}

/// Compresses `message`, padded and closed by `length`.
///
/// The last block's whole lanes are loaded where they lie and the rest is
/// padded in registers, so no load of it waits on a store that cannot forward.
#[inline(never)]
pub(in crate::low) fn sha1_compress_padded_shaext(
    state: &mut [u32; 5],
    message: &[u8],
    length: [u8; 8],
    token: super::cpu::HaveSha1,
) {
    let (_, tail) = message.as_chunks::<64>();
    // SAFETY: `padded` counts the whole lanes of `tail`, which follows
    // `message`'s whole blocks within it, and gives 4 only for three.
    unsafe { finish_padded(state, message, super::sha256::padded(tail, length), token) }
}

/// Compresses `message`'s whole blocks, then the block `padded` describes,
/// and when its `lanes` is 4, a block of zeros closed by its `length`.
///
/// Apart from `sha1_compress_padded_shaext`, so that the padding above it is
/// plain Rust a proof can translate, and inline into it, so that the words
/// reach the block in registers.
///
/// # Safety
///
/// `padded.lanes` must be at most 4, and `message` must hold that many whole
/// 16-byte lanes after its whole blocks, or three when it is 4.
#[inline(always)]
unsafe fn finish_padded(
    state: &mut [u32; 5],
    message: &[u8],
    padded: super::sha256::Padded,
    _token: super::cpu::HaveSha1,
) {
    // SAFETY: `_token` proves the caller checked the `sha`, `ssse3`, and
    // `sse4.1` features. The block reads `state`, `message.len() / 64`
    // blocks of `message` and then `padded.lanes` lanes, or three when that
    // is 4, within `message` as the caller promises, and `BYTE_REVERSE`,
    // and writes `state`.
    unsafe {
        asm!(
            "movdqu (%rdi), %xmm0",
            "pshufd $27, %xmm0, %xmm0",
            "movd 16(%rdi), %xmm1",
            "pslldq $12, %xmm1",
            "movdqa (%rcx), %xmm2",
            // The message's whole blocks, counted down in rdx, which the
            // last borrow leaves at -1 for the padded blocks.
            "3:",
            "sub $1, %rdx",
            "jae 12f",
            // The padded block: r9 whole lanes from rsi, at most three, the
            // lane r10 and r11 hold, zeros, and r8 as the last lane's top
            // word unless that lane is r10 and r11's.
            "cmp $1, %r9",
            "jae 7f",
            "movq %r10, %xmm3",
            "movq %r11, %xmm7",
            "punpcklqdq %xmm7, %xmm3",
            "pxor %xmm4, %xmm4",
            "pxor %xmm5, %xmm5",
            "9:",
            "movq %r8, %xmm6",
            "pshufd $78, %xmm6, %xmm6",
            "4:",
            rounds!(),
            "test %rdx, %rdx",
            "jns 3b",
            // The block after the padded one, when r9 is 4: zeros, then the
            // length.
            "cmp $4, %r9",
            "jne 5f",
            "xor %r9d, %r9d",
            "pxor %xmm3, %xmm3",
            "pxor %xmm4, %xmm4",
            "pxor %xmm5, %xmm5",
            "jmp 9b",
            "7:",
            "movdqu (%rsi), %xmm3",
            "je 8f",
            "movdqu 16(%rsi), %xmm4",
            "cmp $2, %r9",
            "je 13f",
            "movdqu 32(%rsi), %xmm5",
            "movq %r10, %xmm6",
            "movq %r11, %xmm7",
            "punpcklqdq %xmm7, %xmm6",
            "jmp 4b",
            "8:",
            "movq %r10, %xmm4",
            "movq %r11, %xmm7",
            "punpcklqdq %xmm7, %xmm4",
            "pxor %xmm5, %xmm5",
            "jmp 9b",
            "13:",
            "movq %r10, %xmm5",
            "movq %r11, %xmm7",
            "punpcklqdq %xmm7, %xmm5",
            "jmp 9b",
            "12:",
            "movdqu (%rsi), %xmm3",
            "movdqu 16(%rsi), %xmm4",
            "movdqu 32(%rsi), %xmm5",
            "movdqu 48(%rsi), %xmm6",
            "add $64, %rsi",
            "jmp 4b",
            "5:",
            "pshufd $27, %xmm0, %xmm0",
            "movdqu %xmm0, (%rdi)",
            "pextrd $3, %xmm1, 16(%rdi)",
            in("rdi") state.as_mut_ptr(),
            inout("rsi") message.as_ptr() => _,
            inout("rdx") message.len() / 64 => _,
            in("rcx") BYTE_REVERSE.0.as_ptr(),
            in("r8") padded.length,
            inout("r9") padded.lanes => _,
            in("r10") padded.end[0],
            in("r11") padded.end[1],
            out("xmm0") _, out("xmm1") _, out("xmm2") _, out("xmm3") _,
            out("xmm4") _, out("xmm5") _, out("xmm6") _, out("xmm7") _,
            out("xmm8") _, out("xmm9") _,
            options(att_syntax, nostack),
        );
    }
}

/// Compresses the block whose bytes xmm3, xmm4, xmm5, and xmm6 hold into ABCD
/// and E in xmm0 and xmm1, with the byte-reverse shuffle mask in xmm2.
//
// The message schedule is interleaved with the rounds as in Intel's
// "Intel SHA Extensions" paper (2013): for each group `g` of four rounds,
// `sha1msg2` finishes W for group g+1, `sha1msg1` starts W for g+3, and the
// xor folds W[t-8] into W for g+2.
macro_rules! rounds {
    () => {
        concat!(
            "movdqa %xmm0, %xmm8\n",
            "movdqa %xmm1, %xmm9\n",
            "pshufb %xmm2, %xmm3\n",
            "pshufb %xmm2, %xmm4\n",
            "pshufb %xmm2, %xmm5\n",
            "pshufb %xmm2, %xmm6\n",
            // Rounds 0-3: the first group adds `e` directly, since it is not
            // derived from a previous `abcd`.
            "paddd %xmm3, %xmm1\n",
            "movdqa %xmm0, %xmm7\n",
            "sha1rnds4 $0, %xmm1, %xmm0\n",
            // Rounds 4-7
            "sha1nexte %xmm4, %xmm7\n",
            "movdqa %xmm0, %xmm1\n",
            "sha1rnds4 $0, %xmm7, %xmm0\n",
            "sha1msg1 %xmm4, %xmm3\n",
            // Rounds 8-11
            "sha1nexte %xmm5, %xmm1\n",
            "movdqa %xmm0, %xmm7\n",
            "sha1rnds4 $0, %xmm1, %xmm0\n",
            "sha1msg1 %xmm5, %xmm4\n",
            "pxor %xmm5, %xmm3\n",
            // Rounds 12-15
            "sha1msg2 %xmm6, %xmm3\n",
            "sha1nexte %xmm6, %xmm7\n",
            "movdqa %xmm0, %xmm1\n",
            "sha1rnds4 $0, %xmm7, %xmm0\n",
            "sha1msg1 %xmm6, %xmm5\n",
            "pxor %xmm6, %xmm4\n",
            // Rounds 16-19
            "sha1msg2 %xmm3, %xmm4\n",
            "sha1nexte %xmm3, %xmm1\n",
            "movdqa %xmm0, %xmm7\n",
            "sha1rnds4 $0, %xmm1, %xmm0\n",
            "sha1msg1 %xmm3, %xmm6\n",
            "pxor %xmm3, %xmm5\n",
            // Rounds 20-23
            "sha1msg2 %xmm4, %xmm5\n",
            "sha1nexte %xmm4, %xmm7\n",
            "movdqa %xmm0, %xmm1\n",
            "sha1rnds4 $1, %xmm7, %xmm0\n",
            "sha1msg1 %xmm4, %xmm3\n",
            "pxor %xmm4, %xmm6\n",
            // Rounds 24-27
            "sha1msg2 %xmm5, %xmm6\n",
            "sha1nexte %xmm5, %xmm1\n",
            "movdqa %xmm0, %xmm7\n",
            "sha1rnds4 $1, %xmm1, %xmm0\n",
            "sha1msg1 %xmm5, %xmm4\n",
            "pxor %xmm5, %xmm3\n",
            // Rounds 28-31
            "sha1msg2 %xmm6, %xmm3\n",
            "sha1nexte %xmm6, %xmm7\n",
            "movdqa %xmm0, %xmm1\n",
            "sha1rnds4 $1, %xmm7, %xmm0\n",
            "sha1msg1 %xmm6, %xmm5\n",
            "pxor %xmm6, %xmm4\n",
            // Rounds 32-35
            "sha1msg2 %xmm3, %xmm4\n",
            "sha1nexte %xmm3, %xmm1\n",
            "movdqa %xmm0, %xmm7\n",
            "sha1rnds4 $1, %xmm1, %xmm0\n",
            "sha1msg1 %xmm3, %xmm6\n",
            "pxor %xmm3, %xmm5\n",
            // Rounds 36-39
            "sha1msg2 %xmm4, %xmm5\n",
            "sha1nexte %xmm4, %xmm7\n",
            "movdqa %xmm0, %xmm1\n",
            "sha1rnds4 $1, %xmm7, %xmm0\n",
            "sha1msg1 %xmm4, %xmm3\n",
            "pxor %xmm4, %xmm6\n",
            // Rounds 40-43
            "sha1msg2 %xmm5, %xmm6\n",
            "sha1nexte %xmm5, %xmm1\n",
            "movdqa %xmm0, %xmm7\n",
            "sha1rnds4 $2, %xmm1, %xmm0\n",
            "sha1msg1 %xmm5, %xmm4\n",
            "pxor %xmm5, %xmm3\n",
            // Rounds 44-47
            "sha1msg2 %xmm6, %xmm3\n",
            "sha1nexte %xmm6, %xmm7\n",
            "movdqa %xmm0, %xmm1\n",
            "sha1rnds4 $2, %xmm7, %xmm0\n",
            "sha1msg1 %xmm6, %xmm5\n",
            "pxor %xmm6, %xmm4\n",
            // Rounds 48-51
            "sha1msg2 %xmm3, %xmm4\n",
            "sha1nexte %xmm3, %xmm1\n",
            "movdqa %xmm0, %xmm7\n",
            "sha1rnds4 $2, %xmm1, %xmm0\n",
            "sha1msg1 %xmm3, %xmm6\n",
            "pxor %xmm3, %xmm5\n",
            // Rounds 52-55
            "sha1msg2 %xmm4, %xmm5\n",
            "sha1nexte %xmm4, %xmm7\n",
            "movdqa %xmm0, %xmm1\n",
            "sha1rnds4 $2, %xmm7, %xmm0\n",
            "sha1msg1 %xmm4, %xmm3\n",
            "pxor %xmm4, %xmm6\n",
            // Rounds 56-59
            "sha1msg2 %xmm5, %xmm6\n",
            "sha1nexte %xmm5, %xmm1\n",
            "movdqa %xmm0, %xmm7\n",
            "sha1rnds4 $2, %xmm1, %xmm0\n",
            "sha1msg1 %xmm5, %xmm4\n",
            "pxor %xmm5, %xmm3\n",
            // Rounds 60-63
            "sha1msg2 %xmm6, %xmm3\n",
            "sha1nexte %xmm6, %xmm7\n",
            "movdqa %xmm0, %xmm1\n",
            "sha1rnds4 $3, %xmm7, %xmm0\n",
            "sha1msg1 %xmm6, %xmm5\n",
            "pxor %xmm6, %xmm4\n",
            // Rounds 64-67
            "sha1msg2 %xmm3, %xmm4\n",
            "sha1nexte %xmm3, %xmm1\n",
            "movdqa %xmm0, %xmm7\n",
            "sha1rnds4 $3, %xmm1, %xmm0\n",
            "sha1msg1 %xmm3, %xmm6\n",
            "pxor %xmm3, %xmm5\n",
            // Rounds 68-71
            "sha1msg2 %xmm4, %xmm5\n",
            "sha1nexte %xmm4, %xmm7\n",
            "movdqa %xmm0, %xmm1\n",
            "sha1rnds4 $3, %xmm7, %xmm0\n",
            "pxor %xmm4, %xmm6\n",
            // Rounds 72-75
            "sha1msg2 %xmm5, %xmm6\n",
            "sha1nexte %xmm5, %xmm1\n",
            "movdqa %xmm0, %xmm7\n",
            "sha1rnds4 $3, %xmm1, %xmm0\n",
            // Rounds 76-79
            "sha1nexte %xmm6, %xmm7\n",
            "movdqa %xmm0, %xmm1\n",
            "sha1rnds4 $3, %xmm7, %xmm0\n",
            // Feed-forward
            "sha1nexte %xmm9, %xmm1\n",
            "paddd %xmm8, %xmm0\n",
        )
    };
}
use rounds;

/// Byte-reverse shuffle mask: turns four big-endian words into little-endian
/// ones with W[0] in the top lane.
#[repr(C, align(16))]
struct Aligned([u8; 16]);

static BYTE_REVERSE: Aligned = Aligned([15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]);

pub(in crate::low) fn sha1_compress_blocks_avx2(
    state: &mut [u32; 5],
    blocks: &[u8],
    _token: super::cpu::HaveAvx2,
) {
    assert!(blocks.len().is_multiple_of(64));
    if blocks.is_empty() {
        return;
    }
    // SAFETY: the length check proves whole readable blocks and the token proves AVX2.
    unsafe {
        asm_call!(unsafe extern "sysv64" sha1_block_data_order_avx2(state, blocks.as_ptr(), blocks.len() / 64))
    }
}

/// SHA-1 without the SHA extensions or AVX2 on Intel, with aws-lc's
/// `sha1_block_data_order_avx`, imported by `admin/import-aws-lc`. Like
/// SHA-256's, it rotates with `shld`, which pre-Zen AMD cores run slowly, so
/// aws-lc runs it on Intel only, and so does rind.
pub(in crate::low) fn sha1_compress_blocks_avx(
    state: &mut [u32; 5],
    blocks: &[u8],
    _token: super::cpu::HaveAvx,
) {
    assert!(blocks.len().is_multiple_of(64));
    // The routine runs its loop at least once, so zero blocks would read past
    // `blocks`.
    if blocks.is_empty() {
        return;
    }
    // SAFETY: `blocks` is `blocks.len() / 64` readable blocks, and `_token`
    // proves AVX.
    unsafe {
        asm_call!(unsafe extern "sysv64" sha1_block_data_order_avx(state, blocks.as_ptr(), blocks.len() / 64))
    }
}

/// SHA-1 without the SHA extensions or AVX2 on other vendors' CPUs, with
/// aws-lc's `sha1_block_data_order_ssse3`, as aws-lc runs there.
pub(in crate::low) fn sha1_compress_blocks_ssse3(
    state: &mut [u32; 5],
    blocks: &[u8],
    _token: super::cpu::HaveSsse3,
) {
    assert!(blocks.len().is_multiple_of(64));
    // As for the AVX routine.
    if blocks.is_empty() {
        return;
    }
    // SAFETY: `blocks` is `blocks.len() / 64` readable blocks, and `_token`
    // proves SSSE3.
    unsafe {
        asm_call!(unsafe extern "sysv64" sha1_block_data_order_ssse3(state, blocks.as_ptr(), blocks.len() / 64))
    }
}

/// SHA-1 on CPUs without SSSE3, with aws-lc's integer
/// `sha1_block_data_order_nohw`, as aws-lc runs there.
pub(in crate::low) fn sha1_compress_blocks_nohw(state: &mut [u32; 5], blocks: &[u8]) {
    assert!(blocks.len().is_multiple_of(64));
    // As for the AVX routine.
    if blocks.is_empty() {
        return;
    }
    // SAFETY: The slice holds at least one whole block.
    unsafe { compress_nohw(state, blocks) }
}

/// # Safety
///
/// `blocks` must hold at least one whole block.
unsafe fn compress_nohw(state: &mut [u32; 5], blocks: &[u8]) {
    // SAFETY: `blocks` is `blocks.len() / 64` readable blocks.
    unsafe {
        asm_call!(unsafe extern "sysv64" sha1_block_data_order_nohw(state, blocks.as_ptr(), blocks.len() / 64))
    }
}

#[repr(C, align(64))]
struct Table([u32; 40]);
static K_XX_XX: Table = Table(include!("aws_lc/sha1-x86_64.K_XX_XX.rs"));

macro_rules! routine {
    ($name:ident, $file:literal) => {
        #[unsafe(naked)]
        unsafe extern "sysv64" fn $name(state: *mut [u32; 5], data: *const u8, blocks: usize) {
            #[cfg(not(target_vendor = "apple"))]
            core::arch::naked_asm!(include_str!(concat!("aws_lc/", $file, ".linux.s")), K_XX_XX = sym K_XX_XX, options(att_syntax));
            #[cfg(target_vendor = "apple")]
            core::arch::naked_asm!(include_str!(concat!("aws_lc/", $file, ".apple.s")), K_XX_XX = sym K_XX_XX, options(att_syntax));
        }
    };
}
routine!(sha1_block_data_order_avx2, "sha1_block_data_order_avx2");
routine!(sha1_block_data_order_avx, "sha1_block_data_order_avx");
routine!(sha1_block_data_order_ssse3, "sha1_block_data_order_ssse3");
#[unsafe(naked)]
#[cfg_attr(
    target_vendor = "apple",
    unsafe(link_section = "__TEXT,__text_sha1_nohw")
)]
unsafe extern "sysv64" fn sha1_block_data_order_nohw(
    state: *mut [u32; 5],
    data: *const u8,
    blocks: usize,
) {
    #[cfg(not(target_vendor = "apple"))]
    core::arch::naked_asm!(
        include_str!("aws_lc/sha1_block_data_order_nohw.linux.s"),
        options(att_syntax)
    );
    #[cfg(target_vendor = "apple")]
    core::arch::naked_asm!(
        include_str!("aws_lc/sha1_block_data_order_nohw.apple.s"),
        options(att_syntax)
    );
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::low::x86_64::cpu::{HaveAvx, HaveAvx2, HaveSha1, HaveSsse3};
    use crate::low::{ct, generic};

    const START: [u32; 5] = [0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0];

    // The SHA extensions, AVX2, SSSE3, and the vendor hide all but one path from
    // every other test, so each the CPU can run is checked against the
    // portable code directly, on blocks `admin/ctgrind` keeps secret: odd and
    // even block counts, with distinct bytes in every block. That checks
    // Intel's AVX code, which only Intel CPUs without AVX2 pick, on any CPU.
    #[test]
    fn paths_match_generic() {
        let (ssse3, avx, avx2) = (HaveSsse3::check(), HaveAvx::check(), HaveAvx2::check());
        let sha = HaveSha1::check();
        let mut blocks: Vec<u8> = (0..5 * 64u32)
            .map(|i| (i.wrapping_mul(0x9e3779b9) >> 24) as u8)
            .collect();
        ct::secret_slice(&mut blocks);
        for n in 0..=5 {
            let blocks = &blocks[..n * 64];
            let mut wanted = START;
            generic::sha1::sha1_compress_blocks(&mut wanted, blocks);
            let wanted = ct::into_public(wanted);

            let mut got = START;
            sha1_compress_blocks_nohw(&mut got, blocks);
            assert_eq!(ct::into_public(got), wanted, "nohw, {n} blocks");
            if let Some(token) = ssse3 {
                let mut got = START;
                sha1_compress_blocks_ssse3(&mut got, blocks, token);
                assert_eq!(ct::into_public(got), wanted, "ssse3, {n} blocks");
            }
            if let Some(token) = avx {
                let mut got = START;
                sha1_compress_blocks_avx(&mut got, blocks, token);
                assert_eq!(ct::into_public(got), wanted, "avx, {n} blocks");
            }
            if let Some(token) = avx2 {
                let mut got = START;
                sha1_compress_blocks_avx2(&mut got, blocks, token);
                assert_eq!(ct::into_public(got), wanted, "avx2, {n} blocks");
            }
            if let Some(token) = sha {
                let mut got = START;
                sha1_compress_blocks_shaext(&mut got, blocks, token);
                assert_eq!(ct::into_public(got), wanted, "shaext, {n} blocks");
            }
        }
    }

    // Every length up to three blocks, so every place the padding can fall
    // after zero to two whole blocks, with bytes past the message that must
    // not count, across both the standard IV and a non-IV initial state and
    // arbitrary 8-byte lengths.
    #[test]
    fn padded_matches_generic() {
        let Some(token) = HaveSha1::check() else {
            return;
        };
        let bytes: Vec<u8> = (0..4 * 64u32)
            .map(|i| (i.wrapping_mul(0x9e3779b9) >> 24) as u8)
            .collect();
        let alt_state = [0x01234567, 0x89abcdef, 0xfedcba98, 0x76543210, 0xdeadbeef];
        for n in 0..=4 {
            let blocks = &bytes[..n * 64];
            let mut wanted = alt_state;
            generic::sha1::sha1_compress_blocks(&mut wanted, blocks);
            let mut got = alt_state;
            sha1_compress_blocks_shaext(&mut got, blocks, token);
            assert_eq!(got, wanted, "shaext alt_state, {n} blocks");
        }
        for (init, length) in [
            (START, 0x0102030405060708u64.to_be_bytes()),
            (alt_state, 0xfedcba9876543210u64.to_be_bytes()),
        ] {
            for len in 0..=3 * 64 {
                let message = &bytes[..len];
                let (blocks, rest) = crate::low::split_tail::<64, 8>(message);
                let mut wanted = init;
                generic::sha1::sha1_compress_blocks(&mut wanted, blocks);
                let mut padded = [[0u8; 64]; 2];
                let padded = crate::low::pad(rest, length, &mut padded);
                generic::sha1::sha1_compress_blocks(&mut wanted, padded);
                let mut got = init;
                sha1_compress_padded_shaext(&mut got, message, length, token);
                assert_eq!(got, wanted, "{len} bytes");
            }
        }
    }

    // The blocks declare every register they write; this checks they write
    // no other the ABI preserves, on input that takes both blocks' loops and
    // the finish's length block.
    #[cfg(all(rind_abi_check, rind_std))]
    #[test]
    fn abi() {
        let Some(token) = HaveSha1::check() else {
            return;
        };
        let message = [0x5a; 2 * 64 + 60];
        let mut wanted = START;
        generic::sha1::sha1_compress_blocks(&mut wanted, &message[..128]);
        let mut got = START;
        crate::low::abi::call!(
            sha1_compress_blocks_shaext,
            &mut got,
            &message[..128],
            token
        );
        assert_eq!(got, wanted);

        let length = 0x0102030405060708u64.to_be_bytes();
        let mut padded = [[0u8; 64]; 2];
        let padded = crate::low::pad(&message[128..], length, &mut padded);
        generic::sha1::sha1_compress_blocks(&mut wanted, padded);
        let mut got = START;
        crate::low::abi::call!(
            sha1_compress_padded_shaext,
            &mut got,
            &message[..],
            length,
            token
        );
        assert_eq!(got, wanted);
    }
}
