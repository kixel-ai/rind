// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! SHA-256 over up to eight independent chaining values with the SHA-256
//! instructions, several lanes interleaved so that one lane's instructions
//! fill the latency of another's.
//!
//! The four lanes run the Arm SHA-256 instruction sequence in a fixed assembly
//! kernel. Its emitted bytes are checked in the proof pipeline, while
//! differential tests cover padding and lane grouping.

use super::cpu::HaveCryptoExt;
use crate::low::generic::sha256x8::all_of_length;
use crate::low::{pad, sha256_digest, split_tail};

#[unsafe(naked)]
unsafe extern "C" fn sha256_compress_x4(
    states: *mut [[u32; 8]; 4],
    block0: *const u8,
    block1: *const u8,
    block2: *const u8,
    block3: *const u8,
    count: usize,
) {
    core::arch::naked_asm!(
        "stp d8, d9, [sp, #-64]!",
        "stp d10, d11, [sp, #16]",
        "stp d12, d13, [sp, #32]",
        "stp d14, d15, [sp, #48]",
        concat!("adrp x16, ", PageRef!("K256")),
        concat!("add x16, x16, ", PageOffRef!("K256")),
        include_str!("sha256x4.s"),
        K256 = sym super::sha256::K256,
    );
}

/// # Safety
///
/// The four slices must contain the same positive number of whole blocks.
unsafe fn compress_x4(
    _: HaveCryptoExt,
    states: &mut [[u32; 8]; 4],
    b0: &[u8],
    b1: &[u8],
    b2: &[u8],
    b3: &[u8],
) {
    // SAFETY: The token proves SHA-256 support. Each slice has b0.len() / 64
    // readable blocks, and states is exclusively borrowed.
    unsafe {
        asm_call!(unsafe extern "C" sha256_compress_x4(
            states,
            b0.as_ptr(),
            b1.as_ptr(),
            b2.as_ptr(),
            b3.as_ptr(),
            b0.len() / 64,
        ))
    }
}

/// Eight SHA-256 hashes, each continuing chaining value `state` over one of
/// `messages`, which are of equal length, padded and closed by `length`.
/// `messages` holds one to eight; the digests past them are unspecified.
///
/// A group of up to `SERIAL` messages runs the serial routine; more run
/// `WIDTH` lanes at a time.
pub(crate) fn sha256_finish_x8(
    state: &[u32; 8],
    messages: &[&[u8]],
    length: [u8; 8],
) -> [[u8; 32]; 8] {
    match HaveCryptoExt::check() {
        Some(token) => finish(state, messages, length, token),
        None => crate::low::generic::sha256x8::sha256_finish_x8(state, messages, length),
    }
}

/// The lanes [`finish_group`] runs at once. On Apple's M5 a block took 30 ns
/// in one lane, 18.5 ns a lane in four, and 31 ns in eight, which spill
/// registers; eight one-block messages took 1.9 times less time than the
/// serial routine's.
const WIDTH: usize = 4;

/// The most messages in a group that the serial routine beats `WIDTH` lanes
/// on: four lanes cost 4 * 18.5 = 74 ns a block on the M5, and the serial
/// routine 30 ns a message, so it wins up to two, and a group that small
/// would repeat messages to fill its lanes.
const SERIAL: usize = 2;

#[expect(
    clippy::indexing_slicing,
    reason = "messages holds 1 to 8 (asserted), so messages[0] indexes it"
)]
fn finish(
    state: &[u32; 8],
    messages: &[&[u8]],
    length: [u8; 8],
    token: HaveCryptoExt,
) -> [[u8; 32]; 8] {
    assert!((1..=8).contains(&messages.len()));
    let len = messages[0].len();
    assert!(all_of_length(messages, len, 1));
    let (first, second) = messages.split_at(Ord::min(WIDTH, messages.len()));
    let first = finish_chunk(state, first, length, token);
    let second = finish_chunk(state, second, length, token);
    [
        first[0], first[1], first[2], first[3], second[0], second[1], second[2], second[3],
    ]
}

/// The digests of `state` over each of `group`, up to `WIDTH` messages of
/// equal length, padded and closed by `length`; those past it are zero.
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "group holds more than SERIAL messages, so group.len() - 1 and group[0] index it"
)]
fn finish_chunk(
    state: &[u32; 8],
    group: &[&[u8]],
    length: [u8; 8],
    token: HaveCryptoExt,
) -> [[u8; 32]; WIDTH] {
    if group.len() <= SERIAL {
        let serial = crate::low::generic::sha256x8::sha256_finish_x8(state, group, length);
        return [serial[0], serial[1], serial[2], serial[3]];
    }
    // Unused lanes hash the group's last message again.
    let last = group.len() - 1;
    let lanes = [
        group[0],
        group[Ord::min(1, last)],
        group[Ord::min(2, last)],
        group[Ord::min(3, last)],
    ];
    finish_group(state, lanes, length, token)
}

/// The digests of `state` over each of `lanes`, of equal length, padded and
/// closed by `length`.
#[expect(
    clippy::indexing_slicing,
    reason = "whole <= lanes[0].len(), and finish asserts every lane is as long"
)]
fn finish_group(
    state: &[u32; 8],
    lanes: [&[u8]; WIDTH],
    length: [u8; 8],
    token: HaveCryptoExt,
) -> [[u8; 32]; WIDTH] {
    let (whole, _) = split_tail::<64, 8>(lanes[0]);
    let whole = whole.len();
    let mut last0 = [[0u8; 64]; 2];
    let mut last1 = [[0u8; 64]; 2];
    let mut last2 = [[0u8; 64]; 2];
    let mut last3 = [[0u8; 64]; 2];
    let padded = [
        pad(&lanes[0][whole..], length, &mut last0),
        pad(&lanes[1][whole..], length, &mut last1),
        pad(&lanes[2][whole..], length, &mut last2),
        pad(&lanes[3][whole..], length, &mut last3),
    ];
    let whole = [
        &lanes[0][..whole],
        &lanes[1][..whole],
        &lanes[2][..whole],
        &lanes[3][..whole],
    ];
    finish_x4(state, whole, padded, token)
}

fn finish_x4(
    state: &[u32; 8],
    whole: [&[u8]; WIDTH],
    padded: [&[u8]; WIDTH],
    token: HaveCryptoExt,
) -> [[u8; 32]; WIDTH] {
    let mut states = [*state; WIDTH];
    compress_pass(token, &mut states, whole);
    compress_pass(token, &mut states, padded);
    [
        sha256_digest(&states[0]),
        sha256_digest(&states[1]),
        sha256_digest(&states[2]),
        sha256_digest(&states[3]),
    ]
}

/// Compresses the blocks of each of `b`, of equal length, into `states`.
fn compress_pass(token: HaveCryptoExt, states: &mut [[u32; 8]; WIDTH], b: [&[u8]; WIDTH]) {
    let len = b[0].len();
    assert!(len.is_multiple_of(64) && b[1].len() == len && b[2].len() == len && b[3].len() == len);
    if len != 0 {
        // SAFETY: All four lengths are equal, nonzero multiples of 64.
        unsafe { compress_x4(token, states, b[0], b[1], b[2], b[3]) }
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;

    // Checked against the serial routine directly, since a CPU without the
    // SHA-256 instructions never reaches the interleaved one.
    #[test]
    fn interleaved_matches_serial() {
        let Some(token) = HaveCryptoExt::check() else {
            return;
        };
        let _entry = crate::low::Entry::new_secret();
        let state = core::array::from_fn(|i| (i as u32).wrapping_mul(0x9e3779b9));
        let mut messages: [[u8; 200]; 8] =
            core::array::from_fn(|j| core::array::from_fn(|i| (j * 64 + i * 7) as u8));
        // Under ctgrind, the messages are secret, as SLH-DSA's are.
        crate::low::ct::secret_slice(&mut messages);
        for len in [0, 1, 54, 55, 56, 63, 64, 65, 119, 120, 128, 200] {
            for lanes in 1..=8 {
                let messages: Vec<&[u8]> = messages[..lanes].iter().map(|m| &m[..len]).collect();
                let length = ((64 + len as u64) * 8).to_be_bytes();
                let want = crate::low::ct::into_public(
                    crate::low::generic::sha256x8::sha256_finish_x8(&state, &messages, length),
                );
                let got = crate::low::ct::into_public(finish(&state, &messages, length, token));
                assert_eq!(got[..lanes], want[..lanes], "{len} bytes, {lanes} lanes");
            }
        }
    }
}
