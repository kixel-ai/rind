// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

pub(crate) use super::generic::md5::md5_compress_blocks;

cfg_if::cfg_if! {
    if #[cfg(rind_backend = "x86_64")] {
        pub(crate) use super::generic::pbkdf2_vg;
        pub(crate) use super::x86_64::hmac_vg;
        pub(crate) use super::x86_64::sha1_mux::{sha1_compress_blocks, sha1_compress_padded};
        pub(crate) use super::x86_64::sha256_mux::{sha256_compress_blocks, sha256_finish};
        #[cfg(feature = "slh-dsa")]
        pub(crate) use super::x86_64::sha256x8::sha256_finish_x8;
        pub(crate) use super::x86_64::sha512::sha512_compress_blocks;
    } else if #[cfg(rind_backend = "aarch64")] {
        pub(crate) use super::aarch64::pbkdf2_vg;
        pub(crate) use super::generic::hmac_vg;
        pub(crate) use super::aarch64::sha1::{sha1_compress_blocks, sha1_compress_padded};
        pub(crate) use super::aarch64::sha256::{sha256_compress_blocks, sha256_finish};
        #[cfg(feature = "slh-dsa")]
        pub(crate) use super::aarch64::sha256x8::sha256_finish_x8;
        pub(crate) use super::aarch64::sha512::sha512_compress_blocks;
    } else if #[cfg(rind_backend = "arm")] {
        pub(crate) use super::arm::sha_armv4::{
            sha1_compress_blocks, sha1_compress_padded, sha256_compress_blocks, sha256_finish,
            sha512_compress_blocks,
        };
        pub(crate) use super::generic::pbkdf2_vg;
        pub(crate) use super::generic::hmac_vg;
        #[cfg(feature = "slh-dsa")]
        pub(crate) use super::generic::sha256x8::sha256_finish_x8;
    } else if #[cfg(rind_backend = "portable")] {
        pub(crate) use super::portable::sha::{
            sha1_compress_blocks, sha1_compress_padded, sha256_compress_blocks, sha256_finish,
            sha512_compress_blocks,
        };
        pub(crate) use super::generic::pbkdf2_vg;
        pub(crate) use super::generic::hmac_vg;
        #[cfg(feature = "slh-dsa")]
        pub(crate) use super::generic::sha256x8::sha256_finish_x8;
    }
}
