// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::*;

// The SHA extensions, where present, hide the AVX2 path from every
// other test, so it is checked against them directly.
#[test]
fn avx2_matches_serial() {
    let Some(token) = HaveAvx2::check() else {
        return;
    };
    let _entry = crate::low::Entry::new_secret();
    let state = core::array::from_fn(|i| (i as u32).wrapping_mul(0x9e3779b9));
    let messages: [[u8; 200]; 8] =
        core::array::from_fn(|j| core::array::from_fn(|i| (j * 64 + i * 7) as u8));
    for len in [0, 1, 54, 55, 56, 63, 64, 65, 119, 120, 128, 200] {
        for lanes in 1..=8 {
            let messages: Vec<&[u8]> = messages[..lanes].iter().map(|m| &m[..len]).collect();
            let length = ((64 + len as u64) * 8).to_be_bytes();
            let want = crate::low::generic::sha256x8::sha256_finish_x8(&state, &messages, length);
            let got = finish_avx2(&state, &messages, length, token);
            assert_eq!(got[..lanes], want[..lanes], "{len} bytes, {lanes} lanes");
        }
    }
}

// The block against one lane at a time, each lane's chaining value and
// block its own, so a swapped lane or word shows.
#[test]
fn compress_matches_one_lane_at_a_time() {
    let Some(token) = HaveAvx2::check() else {
        return;
    };
    let mut seed = 0x0123_4567_89ab_cdefu64;
    let mut next = || {
        seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (seed >> 32) as u32
    };
    for _ in 0..16 {
        let mut states: [[u32; 8]; 8] = core::array::from_fn(|_| core::array::from_fn(|_| next()));
        let blocks: [[u8; 64]; 8] =
            core::array::from_fn(|_| core::array::from_fn(|_| next() as u8));
        let mut want = states;
        for (state, block) in want.iter_mut().zip(&blocks) {
            super::super::sha256::sha256_compress_blocks_nohw(state, block);
        }
        sha256_compress_x8_avx2(&mut states, &blocks, token);
        assert_eq!(states, want);
    }
}
