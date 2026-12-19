// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

mod aead;
mod ct;
mod high {
    mod agreement;
    mod argon2;
    mod constant_time;
    mod digest;
    mod hkdf;
    mod hmac;
    mod hpke;
    mod kem;
    mod oaep;
    mod signature;
}

/// Asserts that each of `values` equals itself and none of the others.
fn assert_distinct<T: PartialEq + core::fmt::Debug>(values: &[&T]) {
    for (i, a) in values.iter().enumerate() {
        for (j, b) in values.iter().enumerate() {
            assert_eq!(a == b, i == j, "{a:?} == {b:?}");
        }
    }
}
