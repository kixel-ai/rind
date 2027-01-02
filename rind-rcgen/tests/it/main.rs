// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! rind-rcgen's integration tests, one binary so the workspace links one
//! test executable per crate rather than one per file.

#[cfg(not(target_family = "wasm"))]
mod ctgrind;
mod loading;
#[cfg(not(target_family = "wasm"))]
mod parity;
#[cfg(not(target_family = "wasm"))]
mod rustls;
