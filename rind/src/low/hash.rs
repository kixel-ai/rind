// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

#[cfg(rind_backend = "aarch64")]
pub(crate) use super::aarch64::{
    pbkdf2_vg,
    sha1::{sha1_compress_blocks, sha1_compress_padded},
    sha256::{sha256_compress_blocks, sha256_finish},
    sha512::sha512_compress_blocks,
};
#[cfg(rind_backend = "arm")]
pub(crate) use super::arm::sha_armv4::{
    sha1_compress_blocks, sha1_compress_padded, sha256_compress_blocks, sha256_finish,
    sha512_compress_blocks,
};
#[cfg(not(rind_backend = "x86_64"))]
pub(crate) use super::generic::hmac_vg;
pub(crate) use super::generic::md5::md5_compress_blocks;
#[cfg(not(rind_backend = "aarch64"))]
pub(crate) use super::generic::pbkdf2_vg;
#[cfg(rind_backend = "portable")]
pub(crate) use super::portable::sha::{
    sha1_compress_blocks, sha1_compress_padded, sha256_compress_blocks, sha256_finish,
    sha512_compress_blocks,
};
#[cfg(rind_backend = "x86_64")]
pub(crate) use super::x86_64::{
    hmac_vg,
    sha1_mux::{sha1_compress_blocks, sha1_compress_padded},
    sha256_mux::{sha256_compress_blocks, sha256_finish},
    sha512::sha512_compress_blocks,
};
