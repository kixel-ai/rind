// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! One instance of each AES mode, whose types are generic, for
//! `admin/ct-vartime`, which scans only what rind's own library compiles. A
//! key size is a zero-sized marker, so one runs the instructions of them all.
//! Only that scan builds with `--cfg rind_vartime_planted`.

use alloc::vec::Vec;

use super::aes::{Aes, AesCtr, AesCtrStream, CtrNonce};
use super::aes_cbc::{AesCbcDecryptingKey, AesCbcEncryptingKey, CbcIv};
use super::aes_kw::{AesKek, Kw, Kwp};
use crate::Error;
use crate::cipher::Aes256;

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
