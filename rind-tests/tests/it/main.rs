// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! rind's integration tests, one binary so the workspace links one test
//! executable per crate rather than one per file. The crosschecks, which
//! admin/test-scope builds only for the families they cover, and the tests
//! that install a `#[global_allocator]` keep binaries of their own.

mod aws_lc;
mod cctv;
#[cfg(all(feature = "ml-dsa", feature = "slh-dsa"))]
#[path = "../common/mod.rs"]
mod common;
mod cpu;
#[cfg(all(feature = "ml-dsa", feature = "slh-dsa"))]
mod debug;
#[cfg(all(feature = "ml-dsa", feature = "slh-dsa"))]
mod wycheproof;

#[path = "../../../rind-low/src/test/file_test.rs"]
mod file_test;
// A bounds test, not a constant-time one: valgrind does not fault guard pages
// on every target, so ctgrind builds leave it out, and Miri cannot run the
// PROT_NONE mappings it faults on. See UPSTREAM.md, "Valgrind on ARM does not
// fault guard pages".
#[cfg(all(unix, not(feature = "__ctgrind"), not(miri)))]
mod guard_pages;
#[cfg(all(unix, not(feature = "__ctgrind"), not(miri)))]
#[path = "../../../rind-low/src/test/guarded.rs"]
mod guarded;
mod unit;
#[path = "../../../rind-low/src/test/vectors.rs"]
mod vectors;
