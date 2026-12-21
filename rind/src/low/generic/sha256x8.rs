// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

/// Eight SHA-256 hashes, each continuing chaining value `state` over one of
/// `messages`, padded and closed by `length`, one at a time. `messages`
/// holds one to eight; the digests past them are zero.
pub(crate) fn sha256_finish_x8(
    state: &[u32; 8],
    messages: &[&[u8]],
    length: [u8; 8],
) -> [[u8; 32]; 8] {
    let mut digests = [[0u8; 32]; 8];
    finish_each(state, messages, length, &mut digests, 0);
    digests
}

// These take `messages` from `j` in turn, by recursion, which Aeneas
// translates over a slice of borrows where it translates no loop.

/// Fills `digests[j..]` with those of `messages[j..]`, up to eight.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "j < messages.len() and j < 8 = digests.len()"
)]
fn finish_each(
    state: &[u32; 8],
    messages: &[&[u8]],
    length: [u8; 8],
    digests: &mut [[u8; 32]; 8],
    j: usize,
) {
    if j < messages.len() && j < 8 {
        digests[j] = crate::low::sha256_finish(state, messages[j], length);
        finish_each(state, messages, length, digests, j + 1);
    }
}

/// Whether each of `messages[j..]` is `len` bytes long, for the backends
/// whose lanes need one length.
#[cfg(any(rind_backend = "x86_64", rind_backend = "aarch64"))]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "j < messages.len()"
)]
pub(crate) fn all_of_length(messages: &[&[u8]], len: usize, j: usize) -> bool {
    j >= messages.len() || (messages[j].len() == len && all_of_length(messages, len, j + 1))
}
