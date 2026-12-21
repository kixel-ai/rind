// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Streaming Poly1305 uses the generic 64-bit implementation. One-shot
//! ChaCha20-Poly1305 uses stitched assembly outside tests.

#[cfg(test)]
pub use crate::low::generic::poly1305::Poly1305;
pub use crate::low::generic::poly1305::Poly1305 as Unbounded;

#[cfg(test)]
#[path = "poly1305_test.rs"]
mod test;
