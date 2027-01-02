// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

#![deny(unsafe_code)]

// libcrux exposes whole operations rather than the field and bignum
// arithmetic these build on, so the portable backend swaps them at
// this layer.
#[cfg(not(rind_backend = "portable"))]
pub(super) mod aes_gcm;
#[cfg(rind_backend = "portable")]
#[path = "portable/aes_gcm.rs"]
pub(super) mod aes_gcm;
pub(super) mod ed25519;

pub(super) mod aes;
pub(super) mod aes_cbc;
pub(super) mod aes_kw;
pub(super) mod chacha20;
pub(super) mod chacha20poly1305;
pub(super) mod gcm_sealer;
pub(super) mod half_size;
pub(super) mod md5;
#[cfg(feature = "ml-dsa")]
pub(super) mod mldsa;
#[cfg(feature = "alloc")]
pub(super) mod mlkem;
pub(super) mod p256;
pub(super) mod p384;
pub(super) mod p521;
pub(super) mod rng;
#[cfg(feature = "alloc")]
pub(super) mod rsa_key_size;
#[cfg(feature = "alloc")]
pub(super) mod rsa_priv;
#[cfg(feature = "alloc")]
pub(super) mod rsa_pub;
pub(super) mod sha1;
pub(super) mod sha2;
pub(super) mod sha3;
pub(super) mod util;
#[cfg(all(rind_vartime_planted, feature = "alloc"))]
mod vartime_instances;
pub(super) mod x25519;
pub(super) mod xchacha20poly1305;
#[cfg(feature = "alloc")]
pub(super) mod xwing;
