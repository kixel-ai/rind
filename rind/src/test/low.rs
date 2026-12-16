// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! rind-low's `low` module as rind's unit tests see it: those call internals
//! with no public function above them, so they skip the `Entry` check, as
//! rind-low's own unit tests do. Cargo builds one rind-low, with `__test`,
//! for rind's unit and integration tests alike, so only rind's `cfg(test)`
//! can tell them apart, and the integration tests keep the check.

pub(crate) use rind_low::low::*;

use rind_low::low as inner;

/// rind-low's `Entry`, whose `assert_held` checks nothing.
pub(crate) struct Entry {
    _held: inner::Entry,
}

impl Entry {
    #[must_use]
    pub(crate) fn new_public() -> Self {
        Self {
            _held: inner::Entry::new_public(),
        }
    }

    #[must_use]
    #[inline(always)]
    pub(crate) fn new_secret() -> Self {
        Self {
            _held: inner::Entry::new_secret(),
        }
    }

    pub(crate) fn assert_held() {}

    #[inline]
    #[track_caller]
    pub(crate) fn assert_secret_held() {
        inner::Entry::assert_secret_held();
    }
}

/// rind-low's `ct_equal`, which checks for an `Entry` itself, under one.
pub(crate) fn ct_equal(a: &[u8], b: &[u8]) -> bool {
    let _entry = inner::Entry::new_public();
    inner::ct_equal(a, b)
}

/// rind-low's `ct_equal_word`, which checks for an `Entry` itself, under one.
pub(crate) fn ct_equal_word(a: &[u8], b: &[u8]) -> u64 {
    let _entry = inner::Entry::new_public();
    inner::ct_equal_word(a, b)
}
