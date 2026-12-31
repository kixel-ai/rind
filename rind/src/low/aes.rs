// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

#[cfg(test)]
#[cfg(rind_backend = "portable")]
pub(crate) use super::generic::ghash::gcm_model;
#[cfg(rind_backend = "portable")]
pub(crate) use super::portable::{aes::AesKey as PortableAesKey, ghash_nohw::NohwTable};

cfg_if::cfg_if! {
    if #[cfg(rind_backend = "x86_64")] {
        pub(crate) use super::x86_64::aes::{AesDecKey, AesKey};
        pub(crate) use super::x86_64::aes_cbc;
        pub(crate) use super::x86_64::aes_ctr;
        pub(crate) use super::x86_64::aes_gcm;
        pub(crate) use super::x86_64::ghash;
    } else if #[cfg(rind_backend = "aarch64")] {
        pub(crate) use super::aarch64::aes::{AesDecKey, AesKey};
        pub(crate) use super::aarch64::aes_cbc;
        pub(crate) use super::aarch64::aes_ctr;
        pub(crate) use super::aarch64::aes_gcm;
        pub(crate) use super::aarch64::ghash;
    } else if #[cfg(rind_backend = "portable")] {
        pub(crate) use super::portable::aes::{AesDecKey, AesKey};
        pub(crate) use super::portable::aes_cbc;
        pub(crate) use super::portable::aes_ctr;
    }
}
