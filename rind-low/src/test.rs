// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Test infrastructure. rind's own tests include `vectors.rs` and
//! `file_test.rs` by path, so each crate uses only some of their items.

#[allow(dead_code, reason = "shared with rind's tests, which use the rest")]
mod vectors;
#[allow(
    unused_imports,
    reason = "shared with rind's tests, which use the rest"
)]
pub(crate) use vectors::*;

pub(crate) mod bignum;
#[allow(dead_code, reason = "shared with rind's tests, which use the rest")]
pub(crate) mod file_test;
// As `low::guard_pages`, its user here, is.
#[cfg(all(unix, not(feature = "__ctgrind"), not(miri)))]
pub(crate) mod guarded;
pub(crate) mod replay;

#[cfg(any(rind_backend = "x86_64", rind_backend = "aarch64"))]
pub(crate) mod vg_ec;

/// Keccak-f\[1600\]'s 24 round constants, derived per FIPS 202 algorithms 5
/// and 6 from the LFSR x^8 + x^6 + x^5 + x^4 + 1, rather than copied from the
/// table rind's SHA-3 passes in.
#[allow(
    clippy::indexing_slicing,
    reason = "i < 24 bounds every index; a const block cannot iterate"
)]
pub(crate) const KECCAK_RC: [u64; 24] = {
    // rc(t): bit 0 of the LFSR's state after t steps from 1.
    const fn rc(t: usize) -> u64 {
        let mut r: u16 = 1;
        let mut step = 0;
        while step < t % 255 {
            r <<= 1;
            let b8 = (r >> 8) & 1;
            r ^= b8 | (b8 << 4) | (b8 << 5) | (b8 << 6);
            r &= 0xff;
            step += 1;
        }
        (r & 1) as u64
    }
    let mut out = [0; 24];
    let mut i = 0;
    while i < 24 {
        let mut j = 0;
        while j < 7 {
            out[i] |= rc(j + 7 * i) << ((1 << j) - 1);
            j += 1;
        }
        i += 1;
    }
    out
};

#[test]
fn keccak_rc_matches_fips_202() {
    assert_eq!(KECCAK_RC[0], 0x0000_0000_0000_0001);
    assert_eq!(KECCAK_RC[1], 0x0000_0000_0000_8082);
    assert_eq!(KECCAK_RC[2], 0x8000_0000_0000_808a);
    assert_eq!(KECCAK_RC[23], 0x8000_0000_8000_8008);
}
