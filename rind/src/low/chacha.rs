// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

pub(crate) use super::generic::chacha20::{chacha20_block, hchacha20};
#[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
pub(crate) use super::generic::chacha20poly1305;

cfg_if::cfg_if! {
    if #[cfg(rind_backend = "x86_64")] {
        pub(crate) use super::x86_64::chacha20;
        pub(crate) use super::x86_64::chacha20poly1305;
        pub(crate) use super::x86_64::poly1305;
    } else if #[cfg(rind_backend = "aarch64")] {
        pub(crate) use super::aarch64::chacha20;
        pub(crate) use super::aarch64::chacha20poly1305;
        pub(crate) use super::aarch64::poly1305;
    } else if #[cfg(rind_backend = "arm")] {
        pub(crate) use super::arm::chacha20;
        pub(crate) use super::arm::poly1305;
    } else if #[cfg(rind_backend = "portable")] {
        pub(crate) use super::portable::chacha20;
        pub(crate) use super::portable::poly1305;
    }
}
