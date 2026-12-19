// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Intel's MXCSR mitigation where it has nothing to do: see `mcdt.rs`.

/// Holds nothing.
#[must_use]
pub(crate) struct Mcdt;

impl Mcdt {
    /// Does nothing.
    #[inline]
    pub(crate) fn enter() -> Self {
        Self
    }

    /// Does nothing.
    #[cfg(rind_backend = "x86_64")]
    #[inline]
    pub(crate) fn enter_restoring() -> Self {
        Self
    }
}

/// Returns zero where MXCSR is unavailable, such as under Miri.
#[cfg(all(test, rind_backend = "x86_64"))]
pub(super) fn mxcsr() -> u32 {
    0
}
