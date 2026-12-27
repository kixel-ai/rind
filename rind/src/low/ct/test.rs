// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::opaque;

// Narrow words pass through a wider register and 64-bit words may be
// split across two registers. Neither conversion may change a bit.
#[test]
fn barrier_preserves_bits() {
    macro_rules! check {
        ($($t:ty),*) => {$(
            for value in [<$t>::MIN, <$t>::MAX, 0, 1, !1] {
                assert_eq!(opaque(value), value);
            }
        )*};
    }
    check!(u8, u16, u32, u64, usize, i8, i16, i32, i64);
}

/// The ctgrind suite must reach Valgrind through its target runner and client requests.
#[cfg(rind_ctgrind)]
#[test]
fn runs_under_valgrind() {
    use crate::__ctgrind::{RunningMode, running_on_valgrind};

    assert_eq!(running_on_valgrind(), RunningMode::Valgrind);
}
