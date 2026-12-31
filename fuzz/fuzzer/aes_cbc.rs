//! AES-CBC with PKCS#7 padding against aws-lc-rs and RustCrypto, encrypting
//! and decrypting the ciphertext tampered with.

use ::aes::cipher::block_padding::Pkcs7;
use ::aes::cipher::{BlockModeDecrypt, BlockModeEncrypt, KeyIvInit};
use aws_lc_rs::cipher::{
    DecryptionContext, EncryptionContext, PaddedBlockDecryptingKey, PaddedBlockEncryptingKey,
    UnboundCipherKey,
};
use libfuzzer_sys::{arbitrary, arbitrary::Arbitrary};
use rind::cipher::{Aes128, Aes192, Aes256, AesCbcDecryptingKey, AesCbcEncryptingKey, CbcIv};

use crate::aes_oracle::rustcrypto_aes;
use crate::edit;

pub(super) fn check(input: (Operation, [u8; 16], Vec<u8>, edit::Edit)) {
    let (op, iv, msg, edit) = input;
    match op {
        Operation::Aes128 { key } => {
            check_typed::<Aes128>(&key, &aws_lc_rs::cipher::AES_128, iv, msg, edit)
        }
        Operation::Aes192 { key } => {
            check_typed::<Aes192>(&key, &aws_lc_rs::cipher::AES_192, iv, msg, edit)
        }
        Operation::Aes256 { key } => {
            check_typed::<Aes256>(&key, &aws_lc_rs::cipher::AES_256, iv, msg, edit)
        }
    }
}

fn check_typed<A: rind::cipher::Algorithm>(
    key: &A::KeyBytes,
    theirs_algorithm: &'static aws_lc_rs::cipher::Algorithm,
    iv: [u8; 16],
    msg: Vec<u8>,
    edit: edit::Edit,
) {
    let key_bytes = key.as_ref();
    let theirs = || UnboundCipherKey::new(theirs_algorithm, key_bytes).unwrap();
    // Both encrypt alike.
    let mut ct = msg.clone();
    AesCbcEncryptingKey::<A>::new(key)
        .encrypt(CbcIv::assume_unpredictable(iv), &mut ct)
        .unwrap();
    let mut right = msg.clone();
    PaddedBlockEncryptingKey::cbc_pkcs7(theirs())
        .unwrap()
        .less_safe_encrypt(&mut right, EncryptionContext::Iv128(iv.into()))
        .unwrap();
    assert_eq!(ct, right);
    let independent = rustcrypto_aes!(key_bytes, Aes => cbc::Encryptor::<Aes>::new_from_slices(key_bytes, &iv)
        .unwrap()
        .encrypt_padded_vec::<Pkcs7>(&msg));
    assert_eq!(ct, independent);

    // Both decrypt the ciphertext tampered with alike, or refuse it.
    edit.apply(&mut ct);
    let mut ours_out = ct.clone();
    let ours_result = AesCbcDecryptingKey::<A>::new(key)
        .decrypt(&iv, &mut ours_out)
        .map(|pt| pt.to_vec());
    let mut theirs_out = ct.clone();
    let theirs_result = PaddedBlockDecryptingKey::cbc_pkcs7(theirs())
        .unwrap()
        .decrypt(&mut theirs_out, DecryptionContext::Iv128(iv.into()))
        .map(|pt| pt.to_vec());
    let independent = rustcrypto_aes!(key_bytes, Aes => cbc::Decryptor::<Aes>::new_from_slices(key_bytes, &iv)
        .unwrap()
        .decrypt_padded_vec::<Pkcs7>(&ct));
    assert_eq!(ours_result.as_ref().ok(), theirs_result.as_ref().ok());
    assert_eq!(ours_result.is_err(), theirs_result.is_err());
    assert_eq!(ours_result.ok(), independent.ok());
}

#[derive(Arbitrary, Debug)]
pub(super) enum Operation {
    Aes128 { key: [u8; 16] },
    Aes256 { key: [u8; 32] },
    Aes192 { key: [u8; 24] },
}
