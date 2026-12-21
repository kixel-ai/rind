// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! SHA-1 compression with aws-lc's AArch64 assembly, tested but not formally verified.

use crate::low::aarch64::cpu::HaveCryptoExt;
use crate::low::{pad, split_tail};

pub(crate) fn sha1_compress_blocks(state: &mut [u32; 5], blocks: &[u8]) {
    assert!(blocks.len().is_multiple_of(64));
    if blocks.is_empty() {
        return;
    }
    match HaveCryptoExt::check() {
        // SAFETY: The token proves SHA-1 support, and `blocks` holds at least
        // one complete block. Both routines update only the five state words.
        Some(_token) => unsafe {
            asm_call!(unsafe extern "C" sha1_block_data_order_hw(state, blocks.as_ptr(), blocks.len() / 64))
        },
        // SAFETY: The scalar routine reads exactly the nonzero number of
        // complete blocks in the slice and updates the five state words.
        None => unsafe {
            asm_call!(unsafe extern "C" sha1_block_data_order_nohw(state, blocks.as_ptr(), blocks.len() / 64))
        },
    }
}

#[inline(never)]
pub(crate) fn sha1_compress_padded(state: &mut [u32; 5], message: &[u8], length: [u8; 8]) {
    let (blocks, rest) = split_tail::<64, 8>(message);
    if !blocks.is_empty() {
        sha1_compress_blocks(state, blocks);
    }
    let mut last = [[0u8; 64]; 2];
    sha1_compress_blocks(state, pad(rest, length, &mut last));
}

#[unsafe(naked)]
unsafe extern "C" fn sha1_block_data_order_nohw(
    state: *mut [u32; 5],
    data: *const u8,
    blocks: usize,
) {
    #[cfg(not(target_vendor = "apple"))]
    core::arch::naked_asm!(include_str!("aws_lc/sha1_block_data_order_nohw.linux.s"));
    #[cfg(target_vendor = "apple")]
    core::arch::naked_asm!(include_str!("aws_lc/sha1_block_data_order_nohw.apple.s"));
}

#[repr(C, align(64))]
struct Table([u32; 16]);
static CONST: Table = Table(include!("aws_lc/sha1-armv8.const.rs"));

#[unsafe(naked)]
unsafe extern "C" fn sha1_block_data_order_hw(
    state: *mut [u32; 5],
    data: *const u8,
    blocks: usize,
) {
    #[cfg(not(target_vendor = "apple"))]
    core::arch::naked_asm!(include_str!("aws_lc/sha1_block_data_order_hw.linux.s"), const = sym CONST);
    #[cfg(target_vendor = "apple")]
    core::arch::naked_asm!(include_str!("aws_lc/sha1_block_data_order_hw.apple.s"), const = sym CONST);
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::low::generic;
    #[test]
    fn assembly_matches_generic() {
        let blocks: Vec<u8> = (0..5 * 64u32)
            .map(|i| (i.wrapping_mul(0x9e3779b9) >> 24) as u8)
            .collect();
        for n in 0..=5 {
            let mut want = [0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0];
            generic::sha1::sha1_compress_blocks(&mut want, &blocks[..n * 64]);
            let mut got = [0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0];
            sha1_compress_blocks(&mut got, &blocks[..n * 64]);
            assert_eq!(got, want, "{n} blocks");
        }
    }
}
