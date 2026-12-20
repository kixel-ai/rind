// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! SHA-256 over up to eight independent chaining values with the SHA-256
//! instructions, several lanes interleaved so that one lane's instructions
//! fill the latency of another's.
//!
//! The four lanes run the Arm SHA-256 instruction sequence in a fixed assembly
//! kernel. Its emitted bytes are checked in the proof pipeline, while
//! differential tests cover padding and lane grouping.

use super::cpu::HaveCryptoExt;
use crate::low::{pad, split_tail};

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
    clippy::arithmetic_side_effects,
    reason = "messages holds 1 to 8 (asserted), and a group of chunks(WIDTH) 1 to WIDTH of them, so \
              group.len() - 1 indexes it and group.len() <= WIDTH, the digests of each side"
)]
fn finish(
    state: &[u32; 8],
    messages: &[&[u8]],
    length: [u8; 8],
    token: HaveCryptoExt,
) -> [[u8; 32]; 8] {
    assert!((1..=8).contains(&messages.len()));
    let len = messages[0].len();
    assert!(messages.iter().all(|m| m.len() == len));

    let mut digests = [[0u8; 32]; 8];
    for (group, digests) in messages
        .chunks(WIDTH)
        .zip(digests.as_chunks_mut::<WIDTH>().0)
    {
        if group.len() <= SERIAL {
            let serial = crate::low::generic::sha256x8::sha256_finish_x8(state, group, length);
            digests[..group.len()].copy_from_slice(&serial[..group.len()]);
            continue;
        }
        // Unused lanes hash the group's last message again.
        let lanes = core::array::from_fn(|j| group[Ord::min(j, group.len() - 1)]);
        *digests = finish_group(state, lanes, length, token);
    }
    digests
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
    let mut last = [[[0u8; 64]; 2]; WIDTH];
    let mut padded = [&[][..]; WIDTH];
    for ((padded, last), lane) in padded.iter_mut().zip(&mut last).zip(lanes) {
        *padded = pad(&lane[whole..], length, last);
    }
    finish_x4(state, lanes.map(|lane| &lane[..whole]), padded, token)
}

fn finish_x4(
    state: &[u32; 8],
    whole: [&[u8]; WIDTH],
    padded: [&[u8]; WIDTH],
    token: HaveCryptoExt,
) -> [[u8; 32]; WIDTH] {
    let mut states = [*state; WIDTH];
    for [b0, b1, b2, b3] in [whole, padded] {
        let len = b0.len();
        assert!(len.is_multiple_of(64) && [b1, b2, b3].iter().all(|b| b.len() == len));
        if len != 0 {
            // SAFETY: All four lengths are equal, nonzero multiples of 64.
            unsafe { compress_x4(token, &mut states, b0, b1, b2, b3) }
        }
    }
    states.map(|state| crate::low::sha256_digest(&state))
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
