// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! SHA-1 on rind's portable code in `generic`, and the SHA-2 family on aws-lc's C block functions in
//! Rust, `generic::sha256` and `generic::sha512`. On x86_64 those took
//! 0.83-0.93 of aws-lc's own C's time for SHA-256 and 0.94-1.00 for SHA-512
//! from 32 B to 16 KB, where HACL*'s verified `Hacl_Hash_SHA2`, which this
//! ran before, took 0.92-0.99 and 1.25-1.33 on an Intel core and up to 1.17
//! and 1.22 on GitHub's runners.
//!
//! On 32-bit microcontrollers (ESP-IDF or no OS), whose instruction caches
//! are small, SHA-384/512 is the rolled loop in `generic::sha512_rolled`,
//! whose code 32-bit codegen keeps to a few kilobytes. `proofs/Rind/Mcu/`
//! proves both SHA-2 block functions those targets run against FIPS 180-4,
//! with this dispatch.

pub(crate) use crate::low::generic::sha1::sha1_compress_blocks;

/// Compresses whole 64-byte `blocks` into `state`.
pub(crate) fn sha256_compress_blocks(state: &mut [u32; 8], blocks: &[u8]) {
    crate::low::generic::sha256::sha256_compress_blocks(state, blocks);
}

/// Compresses `message`, padded and closed by the big-endian bit `length`.
#[inline(never)]
pub(crate) fn sha1_compress_padded(state: &mut [u32; 5], message: &[u8], length: [u8; 8]) {
    let (blocks, rest) = crate::low::split_tail::<64, 8>(message);
    sha1_compress_blocks(state, blocks);
    let mut last = [[0u8; 64]; 2];
    sha1_compress_blocks(state, crate::low::pad(rest, length, &mut last));
}

/// The digest of `state` followed by `message`, padded and closed by `length`.
#[inline]
pub(crate) fn sha256_finish(state: &[u32; 8], message: &[u8], length: [u8; 8]) -> [u8; 32] {
    let mut h = *state;
    let (blocks, rest) = crate::low::split_tail::<64, 8>(message);
    sha256_compress_blocks(&mut h, blocks);
    let mut last = [[0u8; 64]; 2];
    sha256_compress_blocks(&mut h, crate::low::pad(rest, length, &mut last));
    crate::low::sha256_digest(&h)
}

/// Compresses whole 128-byte `blocks` into `state`.
pub(crate) fn sha512_compress_blocks(state: &mut [u64; 8], blocks: &[u8]) {
    // The rolled loop on 32-bit microcontrollers, as the module comment
    // says. The pointer width, not `rind_limb`, is the switch: the code size
    // is a property of the 32-bit codegen.
    #[cfg(all(
        not(target_pointer_width = "64"),
        any(target_os = "espidf", target_os = "none")
    ))]
    crate::low::generic::sha512_rolled::sha512_compress_blocks(state, blocks);
    #[cfg(not(all(
        not(target_pointer_width = "64"),
        any(target_os = "espidf", target_os = "none")
    )))]
    crate::low::generic::sha512::sha512_compress_blocks(state, blocks);
}

// Miri and wasm builds have no `sha2`.
#[cfg(all(test, not(any(miri, target_family = "wasm"))))]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::sha256_compress_blocks;
    use crate::low::ct;

    #[test]
    fn sha256_compression_matches_rustcrypto() {
        // RustCrypto's shares no code with rind's. Arbitrary chaining states
        // cover HMAC's keyed states as well as a fresh digest.
        for case in 0..64u32 {
            let mut state = core::array::from_fn(|i| {
                case.wrapping_mul(0x9e37_79b9)
                    .rotate_left(i as u32 * 3)
                    .wrapping_add(i as u32)
            });
            if case < 2 {
                state.fill(if case == 0 { 0 } else { u32::MAX });
            }
            let mut blocks: [u8; 64 * 17] = core::array::from_fn(|i| match case {
                0 => 0,
                1 => 0xff,
                _ => (i as u32).wrapping_mul(197).wrapping_add(case) as u8,
            });
            ct::secret_slice(&mut state);
            ct::secret_slice(&mut blocks);
            for count in [0, 1, 2, 3, 8, 17] {
                let mut got = state;
                sha256_compress_blocks(&mut got, &blocks[..count * 64]);
                let mut rustcrypto = ct::into_public(state);
                let public_blocks = ct::into_public(blocks);
                sha2::block_api::compress256(
                    &mut rustcrypto,
                    public_blocks[..count * 64].as_chunks::<64>().0,
                );
                assert_eq!(ct::into_public(got), rustcrypto, "{case}, {count}");
            }
        }
    }
}
