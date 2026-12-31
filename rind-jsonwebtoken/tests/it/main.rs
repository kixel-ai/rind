// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! rind-jsonwebtoken's integration tests, one binary so the workspace links one
//! test executable per crate rather than one per file.

#[path = "../common/mod.rs"]
#[cfg(not(target_family = "wasm"))]
mod common;
mod ctgrind;
#[cfg(not(target_family = "wasm"))]
mod interop;
mod portable;
