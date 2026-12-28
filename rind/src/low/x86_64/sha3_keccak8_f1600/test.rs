// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::*;
use crate::mid::sha3::RC;

// Every count of states, each against the one-state routine, with
// AVX-512 and, as `generic::keccak8` runs it, without.
#[test]
fn matches_one_at_a_time() {
    let states: [[u64; 25]; 8] = core::array::from_fn(|j| {
        core::array::from_fn(|i| ((j * 25 + i) as u64).wrapping_mul(0xbf58476d1ce4e5b9))
    });
    let mut want = states;
    for a in want.iter_mut() {
        super::super::sha3_keccak_f1600::sha3_keccak_f1600(a, &RC);
    }
    for n in 1..=8 {
        let mut got = states;
        sha3_keccak_nof8_f1600(&mut got, n, &RC);
        assert_eq!(got[..n], want[..n], "{n} states");
        let mut got = states;
        crate::low::generic::keccak8::sha3_keccak_nof8_f1600(&mut got, n, &RC);
        assert_eq!(got[..n], want[..n], "{n} states, four at a time");
    }
}
