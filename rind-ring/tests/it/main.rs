// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! rind-ring's integration tests, one binary so the workspace links one
//! test executable per crate rather than one per file.

mod accessors;
mod agreement;
mod ctgrind;
mod differential;
mod ecdsa;
mod ed25519;
mod io;
mod rsa;
mod surfaces;
mod wycheproof;
