// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

#[cfg(rind_backend = "aarch64")]
pub(crate) use super::aarch64::argon2::Argon2Kernel;
#[cfg(not(any(rind_backend = "x86_64", rind_backend = "aarch64")))]
pub(crate) use super::generic::argon2::Argon2Kernel;
pub(crate) use super::generic::argon2::{Argon2Block, Argon2Memory};
#[cfg(rind_backend = "x86_64")]
pub(crate) use super::x86_64::argon2::Argon2Kernel;
