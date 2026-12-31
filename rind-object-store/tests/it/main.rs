// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! rind-object-store's integration tests, one binary so the workspace links one
//! test executable per crate rather than one per file.

#[cfg(not(target_family = "wasm"))]
mod ctgrind;
#[cfg(not(target_family = "wasm"))]
mod pem;
mod portable;
#[cfg(not(target_family = "wasm"))]
mod sign;
