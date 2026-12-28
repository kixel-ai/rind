// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! rind's integration tests, one binary so the workspace links one test
//! executable per crate rather than one per file. The crosschecks, which
//! admin/test-scope builds only for the families they cover, and the tests
//! that install a `#[global_allocator]` keep binaries of their own.

mod aws_lc;
mod cctv;
mod cpu;
#[cfg(feature = "ml-dsa")]
mod debug;
mod unit;
#[cfg(feature = "ml-dsa")]
mod wycheproof;
