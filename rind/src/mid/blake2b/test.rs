// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

#![cfg(panic = "unwind")]

use super::*;

#[test]
#[should_panic(expected = "out_len")]
fn rejects_empty_digest() {
    Blake2b::new(0);
}

#[test]
#[should_panic(expected = "out_len")]
fn rejects_oversized_digest() {
    Blake2b::new(MAX_OUT_LEN + 1);
}
