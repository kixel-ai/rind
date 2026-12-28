// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Test code that rind, its adapters, and the workspace's test crates share.
//! Nothing here depends on rind. A target without `std`, such as the
//! `thumbv6m` one `admin/ctgrind` runs, has only [`sharded!`].

#![cfg_attr(target_os = "none", no_std)]

#[cfg(not(target_os = "none"))]
pub mod freed;
#[cfg(not(target_os = "none"))]
mod redact;
mod shard;
#[cfg(not(target_os = "none"))]
pub mod vectors;

#[cfg(not(target_os = "none"))]
pub use redact::{assert_hides, assert_redacted};
