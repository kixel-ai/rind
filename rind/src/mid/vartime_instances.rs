// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Instances of each public generic type, for `admin/ct-vartime`, which scans
//! only what rind's own library compiles. An AES mode's key size is a
//! zero-sized marker, so one runs the instructions of them all; the others
//! run each algorithm.
//! Only that scan builds with `--cfg rind_vartime_planted`.

use alloc::vec::Vec;

use super::aes::{Aes, AesCtr, AesCtrStream, CtrNonce};
use super::aes_cbc::{AesCbcDecryptingKey, AesCbcEncryptingKey, CbcIv};
use super::aes_kw::{AesKek, Kw, Kwp};
use crate::Error;
use crate::cipher::Aes256;
use crate::{aead, kem};

type Key<T> = fn(&[u8; 32]) -> T;
type Wrap<M> = fn(&AesKek<Aes256, M>, &[u8], &mut [u8]) -> Result<(), Error>;
type Unwrap<M> = for<'a> fn(&AesKek<Aes256, M>, &[u8], &'a mut [u8]) -> Result<&'a mut [u8], Error>;

// Nothing calls them, so these keep them in rind's rlib.
#[used]
static AES: Key<Aes<Aes256>> = Aes::new;
#[used]
static AES_BLOCK: fn(&Aes<Aes256>, &mut [u8; 16]) = Aes::encrypt_block;
#[used]
static CTR: Key<AesCtr<Aes256, 128>> = AesCtr::new;
#[used]
static CTR_APPLY: fn(&AesCtr<Aes256, 128>, CtrNonce, &mut [u8]) -> Result<(), Error> =
    AesCtr::apply_keystream;
#[used]
static CTR_32: Key<AesCtr<Aes256, 32>> = AesCtr::new;
#[used]
static CTR_32_APPLY: fn(&AesCtr<Aes256, 32>, CtrNonce, &mut [u8]) -> Result<(), Error> =
    AesCtr::apply_keystream;
#[used]
static CTR_32_STREAM: fn(&AesCtr<Aes256, 32>, CtrNonce) -> AesCtrStream<'_, Aes256, 32> =
    AesCtr::<Aes256, 32>::stream;
#[used]
static CTR_32_STREAM_APPLY: fn(
    &mut AesCtrStream<'static, Aes256, 32>,
    &mut [u8],
) -> Result<(), Error> = AesCtrStream::apply_keystream;
#[used]
static CTR_STREAM_APPLY: fn(
    &mut AesCtrStream<'static, Aes256, 128>,
    &mut [u8],
) -> Result<(), Error> = AesCtrStream::apply_keystream;
#[used]
static CBC_ENCRYPTING_KEY: Key<AesCbcEncryptingKey<Aes256>> = AesCbcEncryptingKey::new;
#[used]
static CBC_ENCRYPT: fn(&AesCbcEncryptingKey<Aes256>, CbcIv, &mut Vec<u8>) -> Result<(), Error> =
    AesCbcEncryptingKey::encrypt;
#[used]
static CBC_ENCRYPT_BLOCKS: fn(&AesCbcEncryptingKey<Aes256>, CbcIv, &mut [u8]) -> Result<(), Error> =
    AesCbcEncryptingKey::encrypt_blocks;
#[used]
static CBC_DECRYPTING_KEY: Key<AesCbcDecryptingKey<Aes256>> = AesCbcDecryptingKey::new;
#[used]
static CBC_DECRYPT: for<'a> fn(
    &AesCbcDecryptingKey<Aes256>,
    &[u8; 16],
    &'a mut [u8],
) -> Result<&'a mut [u8], Error> = AesCbcDecryptingKey::decrypt;
#[used]
static CBC_DECRYPT_BLOCKS: fn(
    &AesCbcDecryptingKey<Aes256>,
    &[u8; 16],
    &mut [u8],
) -> Result<(), Error> = AesCbcDecryptingKey::decrypt_blocks;
#[used]
static KW: Key<AesKek<Aes256, Kw>> = AesKek::new;
#[used]
static KW_WRAP: Wrap<Kw> = AesKek::<Aes256, Kw>::wrap_key;
#[used]
static KW_UNWRAP: Unwrap<Kw> = AesKek::<Aes256, Kw>::unwrap_key;
#[used]
static KWP_WRAP: Wrap<Kwp> = AesKek::<Aes256, Kwp>::wrap_key;
#[used]
static KWP_UNWRAP: Unwrap<Kwp> = AesKek::<Aes256, Kwp>::unwrap_key;

#[used]
static AEAD: [fn(&[u8; 32], &mut Vec<u8>) -> Result<(), Error>; 2] =
    [aead::<aead::Aes256Gcm>, aead::<aead::ChaCha20Poly1305>];

fn aead<A: aead::Algorithm<KeyBytes = [u8; 32]>>(
    key: &[u8; 32],
    data: &mut Vec<u8>,
) -> Result<(), Error> {
    let nonce = || aead::Nonce::assume_unique_for_key([0; 12]);
    let key = aead::Key::<A>::new(key);
    let mut sealer = aead::Sealer::new(&key, nonce(), &[])?;
    sealer.update(data)?;
    data.extend_from_slice(sealer.finish().as_ref());
    key.seal_in_place_append_tag(nonce(), &[], data)?;
    key.open_in_place(&[0; 12], &[], data).map(|_| ())
}

#[used]
static GCM: fn(&[u8; 32], &[u8], &mut Vec<u8>) -> Result<(), Error> = gcm;

fn gcm(key: &[u8; 32], iv: &[u8], data: &mut Vec<u8>) -> Result<(), Error> {
    let key = aead::gcm::Key::<aead::Aes256Gcm>::new(key, aead::gcm::TagLength::Full);
    key.seal_in_place_append_tag(aead::gcm::Iv::assume_unique_for_key(iv)?, &[], data)?;
    key.open_in_place(iv, &[], data).map(|_| ())
}

#[used]
static HEADER_PROTECTION: [fn(&[u8; 32], &[u8; 16]) -> [u8; 5]; 2] = [
    header_protection::<aead::Aes256Gcm>,
    header_protection::<aead::ChaCha20Poly1305>,
];

fn header_protection<A: aead::quic::QuicAlgorithm<KeyBytes = [u8; 32]>>(
    key: &[u8; 32],
    sample: &[u8; 16],
) -> [u8; 5] {
    aead::quic::HeaderProtectionKey::<A>::new(key).mask(sample)
}

#[used]
static KEM: [fn(&[u8]) -> Result<Vec<u8>, Error>; 4] = [
    kem::<kem::MlKem512>,
    kem::<kem::MlKem768>,
    kem::<kem::MlKem1024>,
    kem::<kem::XWing>,
];

/// Each operation of a KEM, with every secret kept, so none is compiled away.
fn kem<A: kem::Algorithm>(ciphertext: &[u8]) -> Result<Vec<u8>, Error> {
    let key = kem::DecapsulationKey::<A>::generate()?;
    let (_, sent) = key.public_key().encapsulate()?;
    let mut secrets = sent.as_ref().to_vec();
    let received = key.decapsulate(&kem::Ciphertext::new(ciphertext)?);
    secrets.extend_from_slice(received.as_ref());
    if let Some(seed) = key.to_seed() {
        let key = kem::DecapsulationKey::<A>::from_seed(seed.as_bytes());
        secrets.extend_from_slice(key.public_key().encapsulate()?.1.as_ref());
    }
    Ok(secrets)
}

#[used]
static KEM_LOAD: [fn(&[u8]) -> Result<Vec<u8>, Error>; 3] = [
    load_kem::<kem::MlKem512>,
    load_kem::<kem::MlKem768>,
    load_kem::<kem::MlKem1024>,
];

fn load_kem<A: kem::MlKem>(key: &[u8]) -> Result<Vec<u8>, Error> {
    Ok(kem::DecapsulationKey::<A>::new(key)?
        .to_bytes()
        .as_ref()
        .to_vec())
}

#[cfg(feature = "ml-dsa")]
#[used]
static ML_DSA: [fn(&[u8; 32], &[u8]) -> Result<Vec<u8>, Error>; 3] = [
    ml_dsa::<crate::ml_dsa::MlDsa44>,
    ml_dsa::<crate::ml_dsa::MlDsa65>,
    ml_dsa::<crate::ml_dsa::MlDsa87>,
];

#[cfg(feature = "ml-dsa")]
fn ml_dsa<P: crate::ml_dsa::ParameterSet>(
    seed: &[u8; 32],
    message: &[u8],
) -> Result<Vec<u8>, Error> {
    use crate::ml_dsa::{Context, KeyPair};

    let key = KeyPair::<P>::from_seed(seed);
    let mut signer = key.signer(Context::EMPTY);
    signer.update(message);
    let mut out = signer.sign()?.as_ref().to_vec();
    let key = KeyPair::<P>::from_pkcs8(key.to_pkcs8().as_ref())?;
    out.extend_from_slice(key.sign(Context::EMPTY, message)?.as_ref());
    let mut verifier = key.public_key().verifier(Context::EMPTY);
    verifier.update(message);
    verifier.verify(&out)?;
    Ok(out)
}
