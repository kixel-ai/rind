// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

mod vectors;
pub(crate) use vectors::*;

/// Steps an AES Monte Carlo test's key, per AESAVS section 6.4: XORs it with
/// the low bits of a round's last two outputs, as many as the key holds.
pub(crate) fn aes_mct_next_key(key: &mut [u8], second_last: &[u8; 16], last: &[u8; 16]) {
    let outputs = [&second_last[..], &last[..]].concat();
    let start = 32 - key.len();
    for (k, o) in key.iter_mut().zip(&outputs[start..]) {
        *k ^= o;
    }
}

/// Whether this is ctgrind's debug build, under which valgrind runs SLH-DSA
/// hundreds of times slower than it runs natively: hours for its tests. Its
/// tests then check only the 128f sets, which take every code path the
/// others do, and whose secrets the others handle alike.
#[cfg(feature = "slh-dsa")]
pub(crate) const CTGRIND_DEBUG: bool = cfg!(all(feature = "__ctgrind", debug_assertions));

pub(crate) mod bignum;
mod binsec;
pub(crate) mod file_test;
#[cfg(rind_backend = "portable")]
mod qemu;
pub(crate) mod replay;
mod shard;
pub(crate) use shard::sharded;

#[cfg(any(rind_backend = "x86_64", rind_backend = "aarch64"))]
pub(crate) mod vg_ec;

/// Asserts that each of `values` equals itself and none of the others.
pub(crate) fn assert_distinct<T: PartialEq + core::fmt::Debug>(values: &[&T]) {
    for (i, a) in values.iter().enumerate() {
        for (j, b) in values.iter().enumerate() {
            assert_eq!(a == b, i == j, "{a:?} == {b:?}");
        }
    }
}
