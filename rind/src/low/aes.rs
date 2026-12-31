// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

#[cfg(rind_backend = "aarch64")]
pub(crate) use super::aarch64::{
    aes::{AesDecKey, AesKey},
    aes_cbc, aes_ctr, aes_gcm, ghash,
};
#[cfg(test)]
#[cfg(rind_backend = "portable")]
pub(crate) use super::generic::ghash::gcm_model;
#[cfg(rind_backend = "portable")]
pub(crate) use super::portable::{aes::AesKey as PortableAesKey, ghash_nohw::NohwTable};
#[cfg(rind_backend = "portable")]
pub(crate) use super::portable::{
    aes::{AesDecKey, AesKey},
    aes_cbc, aes_ctr,
};
#[cfg(rind_backend = "x86_64")]
pub(crate) use super::x86_64::{
    aes::{AesDecKey, AesKey},
    aes_cbc, aes_ctr, aes_gcm, ghash,
};
