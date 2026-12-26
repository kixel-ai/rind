// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

#[cfg(test)]
#[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
pub(crate) use super::generic::ghash::gcm_model;
#[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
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
    } else if #[cfg(rind_backend = "arm")] {
        pub(crate) use super::arm::aes::{AesDecKey, AesKey};
        pub(crate) use super::arm::aes_cbc;
        pub(crate) use super::arm::aes_ctr;
        pub(crate) use super::arm::aesv8_armx::AesHwKey;
        pub(crate) use super::arm::ghash_armv4::NeonTable;
        pub(crate) use super::arm::ghashv8_armx::GhashTable;
        pub(crate) use super::arm::vpaes_armv7::NeonKey;
    } else if #[cfg(rind_backend = "portable")] {
        pub(crate) use super::portable::aes::{AesDecKey, AesKey};
        pub(crate) use super::portable::aes_cbc;
        pub(crate) use super::portable::aes_ctr;
    }
}
