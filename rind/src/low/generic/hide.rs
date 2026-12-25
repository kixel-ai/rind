// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! An optimisation barrier for 32-bit values, in a module of its own so the
//! arithmetic it guards may keep its debug assertions
//! (`low::tests::no_debug_assert_beside_unsafe`).
//!
//! Delegates to [`crate::low::ct::opaque_u32`] so every target uses the same
//! `cfg` gate for inline assembly.

pub(crate) use crate::low::ct::opaque_u32 as hide;
