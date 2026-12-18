// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// Shared with rind-low's tests, whose crate holds them.
#[path = "../../rind-low/src/test/vectors.rs"]
#[allow(dead_code, reason = "shared with rind-low's tests, which use the rest")]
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

pub(crate) mod binsec;
#[path = "../../rind-low/src/test/file_test.rs"]
#[allow(dead_code, reason = "shared with rind-low's tests, which use the rest")]
pub(crate) mod file_test;
pub(crate) mod low;
#[cfg(rind_backend = "portable")]
mod qemu;
mod shard;
pub(crate) use shard::sharded;
