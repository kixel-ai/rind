// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Runs rind's public API with each caller's slice against a `PROT_NONE`
//! page, so a kernel's load or store past either end faults. Valgrind cannot
//! decode the fastest tiers and AddressSanitizer does not instrument
//! assembly, so nothing else checks their bounds. rind-low's own guard page
//! tests (`low::guard_pages`) call the kernels the API cannot reach whole.

use rind::aead::{self, Nonce, gcm};
use rind::cipher::{
    AES_128, AES_256, AesCbcDecryptingKey, AesCbcEncryptingKey, AesCtr, CbcIv, ChaCha20,
};
use rind::{constant_time, digest, hmac};

use crate::guarded::{Guarded, LONG_AEAD_LENS, MAX_LEN, message};

#[test]
fn aead() {
    let mut in_out = Guarded::new();
    let mut aad = Guarded::new();
    for algorithm in [
        &aead::AES_128_GCM,
        &aead::AES_192_GCM,
        &aead::AES_256_GCM,
        &aead::CHACHA20_POLY1305,
    ] {
        let key = aead::Key::new(algorithm, &[7; 32][..algorithm.key_len()]).unwrap();
        let nonce = || Nonce::assume_unique_for_key([9; 12]);
        let check = |aad: &[u8], in_out: &mut [u8]| {
            // The reference seals unguarded copies.
            let (unguarded_aad, mut expect) = (aad.to_vec(), in_out.to_vec());
            let tag = key
                .seal_in_place_separate_tag(nonce(), &unguarded_aad, &mut expect)
                .unwrap();
            let plain = in_out.to_vec();
            let got = key
                .seal_in_place_separate_tag(nonce(), aad, in_out)
                .unwrap();
            assert_eq!((&*in_out, got.as_ref()), (&expect[..], tag.as_ref()));
            key.open_in_place_separate_tag(nonce(), aad, tag, in_out)
                .unwrap();
            assert_eq!(in_out, plain);
        };
        for len in 0..=MAX_LEN {
            in_out.each(&message(len), |buf| check(&[1; 13], buf));
            aad.each(&message(len), |aad| check(aad, &mut message(67)));
        }
        for len in LONG_AEAD_LENS {
            in_out.each(&message(len), |buf| check(&[1; 13], buf));
        }
    }
}

// An IV of other than 12 bytes, and a truncated tag, are buffers of their own.
#[test]
fn aes_gcm_any_iv_and_tag() {
    let mut iv = Guarded::new();
    let mut tag = Guarded::new();
    for tag_len in [gcm::TagLength::Full, gcm::TagLength::Truncated120] {
        let key = gcm::Key::new(&AES_128, &[7; 16], tag_len).unwrap();
        for len in 1..=200 {
            iv.each(&message(len), |iv| {
                let seal = |in_out: &mut [u8]| {
                    let iv = gcm::Iv::assume_unique_for_key(iv).unwrap();
                    key.seal_in_place_separate_tag(iv, b"aad", in_out).unwrap()
                };
                let mut expect = message(70);
                let sealed = seal(&mut expect);
                tag.each(sealed.as_ref(), |tag| {
                    let iv = gcm::Iv::assume_unique_for_key(iv).unwrap();
                    let mut in_out = expect.clone();
                    key.open_in_place_separate_tag(iv, b"aad", tag, &mut in_out)
                        .unwrap();
                    assert_eq!(in_out, message(70));
                });
            });
        }
    }
}

#[test]
fn ciphers() {
    let mut guarded = Guarded::new();
    let ctr = AesCtr::new(&AES_256, &[7; 32], 32).unwrap();
    let chacha = ChaCha20::new(&[7; 32]);
    let cbc_enc = AesCbcEncryptingKey::new(&AES_128, &[7; 16]).unwrap();
    let cbc_dec = AesCbcDecryptingKey::new(&AES_128, &[7; 16]).unwrap();
    for len in 0..=MAX_LEN {
        let src = message(len);
        let mut expect = src.clone();
        ctr.apply_keystream(&[3; 16], &mut expect).unwrap();
        guarded.each(&src, |buf| {
            ctr.apply_keystream(&[3; 16], buf).unwrap();
            assert_eq!(buf, expect);
        });

        let mut expect = src.clone();
        chacha.apply_keystream(&[3; 12], 1, &mut expect).unwrap();
        guarded.each(&src, |buf| {
            chacha.apply_keystream(&[3; 12], 1, buf).unwrap();
            assert_eq!(buf, expect);
        });

        if len % 16 == 0 {
            let iv = || CbcIv::assume_unpredictable([3; 16]);
            let mut expect = src.clone();
            cbc_enc.encrypt_blocks(iv(), &mut expect).unwrap();
            guarded.each(&src, |buf| {
                cbc_enc.encrypt_blocks(iv(), buf).unwrap();
                assert_eq!(buf, expect);
                cbc_dec.decrypt_blocks(&[3; 16], buf).unwrap();
                assert_eq!(buf, src);
            });
        }
    }
}

// The one-shot digest hands the caller's slice, tail included, straight to
// the block and finishing functions; an incremental update after a buffered
// prefix reaches them at an offset into the slice. HMAC reaches the same ones.
#[test]
fn digests() {
    let mut guarded = Guarded::new();
    let hmac_key = hmac::Key::new(&hmac::HMAC_SHA256, &[7; 32]);
    let algorithms = [
        &digest::legacy::MD5,
        &digest::legacy::SHA1,
        &digest::SHA256,
        &digest::SHA384,
        &digest::SHA512,
        &digest::SHA3_256,
    ];
    for len in 0..=MAX_LEN {
        let src = message(len);
        for algorithm in algorithms {
            let expect = digest::digest(algorithm, &src);
            guarded.each(&src, |buf| {
                assert_eq!(digest::digest(algorithm, buf).as_ref(), expect.as_ref());
            });
            // `update` after a buffered partial block first tops up the buffer
            // from the slice, then hands the slice's rest to the block function.
            let mut prefixed = vec![9; 5];
            prefixed.extend_from_slice(&src);
            let expect = digest::digest(algorithm, &prefixed);
            guarded.each(&src, |buf| {
                let mut context = digest::Context::new(algorithm);
                context.update(&[9; 5]);
                context.update(buf);
                assert_eq!(context.finish().as_ref(), expect.as_ref());
            });
        }
        let expect = hmac::sign(&hmac_key, &src);
        guarded.each(&src, |buf| {
            assert_eq!(hmac::sign(&hmac_key, buf).as_ref(), expect.as_ref());
        });
    }
}

#[test]
fn compare() {
    let mut a = Guarded::new();
    let mut b = Guarded::new();
    for len in 0..=MAX_LEN {
        let src = message(len);
        a.each(&src, |a| {
            b.each(&src, |b| constant_time::verify(a, b).unwrap())
        });
    }
}
