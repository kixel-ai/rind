// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! zeroize's `ZeroizeOnDrop` on every public type that wipes itself on drop.
//!
//! `tests/zeroing.rs` checks each of these, and with the `zeroize` feature
//! requires the trait of every type it checks, so a key type it gains must
//! gain its line here too. Run `admin/drop-manifest --fix` to regenerate the
//! downstream drop-glue inventory from this list and the zeroing tests.
//!
//! `hpke::PublicKey` is left out. It holds no secret, and wipes itself only of
//! bytes that moving it may have copied from the stack.

use zeroize::ZeroizeOnDrop;

macro_rules! wipes {
    ($($(#[$cfg:meta])? $ty:ty),* $(,)?) => {
        $($(#[$cfg])? impl ZeroizeOnDrop for $ty {})*
    };
}

wipes!(
    // Its variants wipe their whole values, leaving only the tag that names
    // the algorithm.
    #[cfg(feature = "alloc")]
    crate::KeyPair,
    crate::aead::NonceCounter,
    crate::aead::RandomizedNonceKey,
    crate::cipher::ChaCha20,
    crate::ecdsa::KeyPair,
    crate::ecdsa::Scalar,
    crate::ed25519::KeyPair,
    crate::ed25519::Seed,
    #[cfg(feature = "alloc")]
    crate::encoding::Pkcs8,
    crate::encoding::Sec1,
    crate::hkdf::Prk,
    crate::hkdf::Salt,
    crate::hmac::Context,
    crate::hmac::Key,
    #[cfg(feature = "alloc")]
    crate::hpke::Exporter,
    #[cfg(feature = "alloc")]
    crate::hpke::PrivateKey,
    #[cfg(feature = "alloc")]
    crate::hpke::PrivateKeyBytes,
    #[cfg(feature = "alloc")]
    crate::hpke::Recipient,
    #[cfg(feature = "alloc")]
    crate::hpke::Sender,
    crate::pbkdf2::Secret,
    #[cfg(feature = "alloc")]
    crate::rsa::DecryptingKey,
    #[cfg(feature = "alloc")]
    crate::rsa::KeyPair,
    #[cfg(feature = "alloc")]
    crate::rsa::Plaintext,
);

impl<A: crate::cipher::Algorithm> ZeroizeOnDrop for crate::cipher::Aes<A> {}
impl<A: crate::cipher::Algorithm> ZeroizeOnDrop for crate::cipher::AesCbcDecryptingKey<A> {}
impl<A: crate::cipher::Algorithm> ZeroizeOnDrop for crate::cipher::AesCbcEncryptingKey<A> {}
impl<A: crate::cipher::Algorithm, const N: u8> ZeroizeOnDrop for crate::cipher::AesCtr<A, N> {}
impl<A: crate::cipher::Algorithm, const N: u8> ZeroizeOnDrop
    for crate::cipher::AesCtrStream<'_, A, N>
{
}
impl ZeroizeOnDrop for crate::cipher::ChaCha20Stream<'_> {}
impl<A: crate::cipher::Algorithm, M: crate::key_wrap::Mode> ZeroizeOnDrop
    for crate::key_wrap::AesKek<A, M>
{
}

// Its value wipes itself in its heap block before the block is freed, leaving
// only the pointer, which is no secret.
#[cfg(feature = "alloc")]
impl<T: ZeroizeOnDrop> ZeroizeOnDrop for crate::Boxed<T> {}
impl<A: crate::aead::Algorithm> ZeroizeOnDrop for crate::aead::Key<A> {}
impl<A: crate::aead::Algorithm> ZeroizeOnDrop for crate::aead::Sealer<'_, A> {}
impl<A: crate::aead::gcm::AesGcmAlgorithm> ZeroizeOnDrop for crate::aead::gcm::Key<A> {}
impl<A: crate::aead::quic::QuicAlgorithm> ZeroizeOnDrop
    for crate::aead::quic::HeaderProtectionKey<A>
{
}
impl<A: crate::agreement::Algorithm> ZeroizeOnDrop for crate::agreement::PrivateKey<A> {}
impl<A: crate::agreement::Algorithm> ZeroizeOnDrop for crate::agreement::Scalar<A> {}
impl<A: crate::agreement::Algorithm> ZeroizeOnDrop for crate::agreement::SharedSecret<A> {}
#[cfg(feature = "alloc")]
impl<A: crate::kem::Algorithm> ZeroizeOnDrop for crate::kem::Seed<A> {}
#[cfg(feature = "alloc")]
impl<A: crate::kem::Algorithm> ZeroizeOnDrop for crate::kem::DecapsulationKey<A> {}
#[cfg(feature = "alloc")]
impl<A: crate::kem::Algorithm> ZeroizeOnDrop for crate::kem::EncapsulationKey<A> {}
#[cfg(feature = "alloc")]
impl<A: crate::kem::MlKem> ZeroizeOnDrop for crate::kem::DecapsulationKeyBytes<A> {}
#[cfg(feature = "alloc")]
impl<A: crate::kem::Algorithm> ZeroizeOnDrop for crate::kem::SharedSecret<A> {}
#[cfg(feature = "ml-dsa")]
impl ZeroizeOnDrop for crate::ml_dsa::Seed {}
#[cfg(feature = "ml-dsa")]
impl<P: crate::ml_dsa::ParameterSet> ZeroizeOnDrop for crate::ml_dsa::KeyPair<P> {}
