// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! An aligned word load for `poly1305_32`, which no target runs: only its
//! tests and `admin/spec-tests`, which compares it with its Lean model
//! (`proofs/Rind/Mcu/WordCast.lean`), compile it.

/// `bytes` as words, when it starts on a word and is whole words.
#[inline(always)]
pub(super) fn aligned(bytes: &[u8]) -> Option<&[u32]> {
    if (address(bytes) | bytes.len()) & 3 != 0 {
        return None;
    }
    // SAFETY: `bytes` starts on a word.
    Some(unsafe { words(bytes) })
}

/// Where `bytes` starts.
#[inline(always)]
fn address(bytes: &[u8]) -> usize {
    bytes.as_ptr().addr()
}

/// The `bytes.len() / 4` whole words of `bytes`.
///
/// # Safety
///
/// `bytes` must start on a word.
#[inline(always)]
unsafe fn words(bytes: &[u8]) -> &[u32] {
    // SAFETY: the caller's `bytes` is aligned for `u32` and holds
    // `bytes.len()` initialized bytes, at least `bytes.len() / 4` words, and
    // every bit pattern is a `u32`. The words borrow `bytes`.
    unsafe { core::slice::from_raw_parts(bytes.as_ptr().cast::<u32>(), bytes.len() / 4) }
}
