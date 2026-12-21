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

/// Only `admin/ctgrind` builds `__ctgrind`, to run under valgrind. Run any
/// other way, as by a target runner it did not replace, or built against
/// crabgrind's stub header, whose requests do nothing, the suite would pass
/// with no secret checked.
#[cfg(feature = "__ctgrind")]
#[test]
fn runs_under_valgrind() {
    use crabgrind::valgrind;

    assert!(valgrind::running_mode() == valgrind::RunningMode::Valgrind);
}
