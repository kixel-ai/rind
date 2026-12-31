//! Each AEAD sealing and opening, tampered with, against aws-lc-rs's and
//! RustCrypto's, and AES-GCM with any IV and tag length against aws-lc's,
//! which aws-lc-rs does not expose, and SP 800-38D's construction over
//! RustCrypto's AES, GHASH, and CTR, since RustCrypto's AES-GCM fixes both
//! lengths in its type and takes no tag shorter than 12 bytes.

use ::aes::cipher::{BlockCipherEncrypt, KeyIvInit, StreamCipher};
use aes_gcm::aead::consts::U12;
use aes_gcm::aead::{AeadInOut, KeyInit};
use ghash::GHash;
use ghash::universal_hash::UniversalHash;
use libfuzzer_sys::{arbitrary, arbitrary::Arbitrary};
use rind::aead::{Aes128Gcm, Aes192Gcm, Aes256Gcm, Algorithm, ChaCha20Poly1305, Key, Nonce, gcm};

use crate::aes_oracle::rustcrypto_aes;
use crate::edit;

pub(super) fn check(input: (Operation, edit::Edit)) {
    let (op, edit) = input;
    match &op {
        Operation::Gcm {
            key,
            key_len,
            iv,
            tag_len,
            aad,
            plain,
        } => {
            let tag_len = TAG_LENGTHS[usize::from(*tag_len) % TAG_LENGTHS.len()];
            let key = &key[..key_len.bytes()];
            match key_len {
                AesKeyLen::Aes128 => gcm_any::<Aes128Gcm>(key, iv, tag_len, aad, plain, &edit),
                AesKeyLen::Aes192 => gcm_any::<Aes192Gcm>(key, iv, tag_len, aad, plain, &edit),
                AesKeyLen::Aes256 => gcm_any::<Aes256Gcm>(key, iv, tag_len, aad, plain, &edit),
            }
        }
        Operation::ChaCha20Poly1305 {
            key,
            nonce,
            aad,
            plain,
        } => one_shot::<ChaCha20Poly1305>(
            &aws_lc_rs::aead::CHACHA20_POLY1305,
            rustcrypto::<chacha20poly1305::ChaCha20Poly1305>,
            key,
            nonce,
            aad,
            plain,
            &edit,
        ),
        Operation::Aes128Gcm {
            key,
            nonce,
            aad,
            plain,
        } => one_shot::<Aes128Gcm>(
            &aws_lc_rs::aead::AES_128_GCM,
            rustcrypto::<aes_gcm::AesGcm<::aes::Aes128, U12>>,
            key,
            nonce,
            aad,
            plain,
            &edit,
        ),
        Operation::Aes192Gcm {
            key,
            nonce,
            aad,
            plain,
        } => one_shot::<Aes192Gcm>(
            &aws_lc_rs::aead::AES_192_GCM,
            rustcrypto::<aes_gcm::AesGcm<::aes::Aes192, U12>>,
            key,
            nonce,
            aad,
            plain,
            &edit,
        ),
        Operation::Aes256Gcm {
            key,
            nonce,
            aad,
            plain,
        } => one_shot::<Aes256Gcm>(
            &aws_lc_rs::aead::AES_256_GCM,
            rustcrypto::<aes_gcm::AesGcm<::aes::Aes256, U12>>,
            key,
            nonce,
            aad,
            plain,
            &edit,
        ),
    }
}

/// `aad` in one part, which rind's fused kernels take, then in parts of a
/// length `seed` picks, which its other path does.
pub(super) fn aad_parts(aad: &[u8], seed: u8) -> [Vec<&[u8]>; 2] {
    [vec![aad], aad.chunks(1 + usize::from(seed) % 64).collect()]
}

fn one_shot<A: Algorithm>(
    theirs: &'static aws_lc_rs::aead::Algorithm,
    independent: Independent,
    key: &A::KeyBytes,
    nonce: &[u8; 12],
    aad: &[u8],
    plain: &[u8],
    edit: &edit::Edit,
) {
    let k = Key::<A>::new(key);
    let key = key.as_ref();
    let right = baseline_encrypt(theirs, key, nonce, aad, plain);
    let mut tampered = [&right.0[..], &right.1].concat();
    let changed = edit.apply(&mut tampered);
    for parts in aad_parts(aad, nonce[0]) {
        let mut cipher = plain.to_vec();
        let tag = k
            .seal_in_place_separate_tag(Nonce::assume_unique_for_key(*nonce), &parts, &mut cipher)
            .unwrap();
        assert_eq!((&cipher, tag.as_ref()), (&right.0, &right.1[..]));

        k.open_in_place_separate_tag(nonce, &parts, tag, &mut cipher)
            .unwrap();
        assert_eq!(cipher, plain);
    }
    assert_eq!(
        Some([&right.0[..], &right.1].concat()),
        independent(Op::Seal, key, nonce, aad, plain)
    );

    // Each opens the sealed message tampered with alike, and refuses it if
    // it changed.
    let independent_result = independent(Op::Open, key, nonce, aad, &tampered);
    let theirs_result = baseline_decrypt(theirs, key, nonce, aad, tampered.clone());
    assert_eq!(theirs_result, independent_result);
    for parts in aad_parts(aad, nonce[0]) {
        let mut sealed = tampered.clone();
        let ours_result = k
            .open_in_place(nonce, &parts, &mut sealed)
            .map(|plain| plain.to_vec());
        assert_eq!(ours_result.as_ref().ok(), theirs_result.as_ref());
        assert_eq!(ours_result.is_err(), changed);
    }
}

/// RustCrypto's sealing or opening of `input`, or `None` if it refuses it.
type Independent = fn(Op, &[u8], &[u8; 12], &[u8], &[u8]) -> Option<Vec<u8>>;

fn rustcrypto<A: AeadInOut + KeyInit>(
    op: Op,
    key: &[u8],
    nonce: &[u8; 12],
    aad: &[u8],
    input: &[u8],
) -> Option<Vec<u8>> {
    let cipher = A::new_from_slice(key).unwrap();
    let nonce = nonce.as_slice().try_into().unwrap();
    let mut out = input.to_vec();
    match op {
        Op::Seal => {
            let tag = cipher
                .encrypt_inout_detached(nonce, aad, out.as_mut_slice().into())
                .ok()?;
            out.extend_from_slice(&tag);
        }
        Op::Open => {
            let tag = out.split_off(out.len().checked_sub(16)?);
            cipher
                .decrypt_inout_detached(
                    nonce,
                    aad,
                    out.as_mut_slice().into(),
                    tag.as_slice().try_into().unwrap(),
                )
                .ok()?;
        }
    }
    Some(out)
}

/// AES-GCM under an IV and tag of any length, built from RustCrypto's AES,
/// GHASH, and CTR as NIST SP 800-38D sections 7.1 and 7.2 build it: the
/// sealed input with its tag of `tag_len` bytes, or the opened input, or
/// `None` if its tag does not authenticate it.
fn rustcrypto_gcm_any(
    op: Op,
    key: &[u8],
    iv: &[u8],
    tag_len: usize,
    aad: &[u8],
    input: &[u8],
) -> Option<Vec<u8>> {
    fn ghash(h: &::aes::Block, parts: [&[u8]; 2]) -> [u8; 16] {
        let mut ghash = GHash::new(h);
        for part in parts {
            ghash.update_padded(part);
        }
        let mut lengths = [0u8; 16];
        lengths[..8].copy_from_slice(&(8 * parts[0].len() as u64).to_be_bytes());
        lengths[8..].copy_from_slice(&(8 * parts[1].len() as u64).to_be_bytes());
        ghash.update(&[lengths.into()]);
        ghash.finalize().into()
    }

    rustcrypto_aes!(key, Aes => {
        let aes = Aes::new_from_slice(key).unwrap();
        let mut h = ::aes::Block::default();
        aes.encrypt_block(&mut h);
        let j0 = match iv.len() {
            12 => {
                let mut j0 = [0u8; 16];
                j0[..12].copy_from_slice(iv);
                j0[15] = 1;
                j0
            }
            _ => ghash(&h, [&[], iv]),
        };
        let mut counter = j0;
        let low = u32::from_be_bytes(j0[12..].try_into().unwrap()).wrapping_add(1);
        counter[12..].copy_from_slice(&low.to_be_bytes());
        let mut mask = j0.into();
        aes.encrypt_block(&mut mask);
        let tag = |ciphertext: &[u8]| -> Vec<u8> {
            let s = ghash(&h, [aad, ciphertext]);
            mask.iter().zip(s).map(|(t, s)| t ^ s).take(tag_len).collect()
        };
        let (mut out, expected) = match op {
            Op::Seal => (input.to_vec(), None),
            Op::Open => {
                let (ciphertext, expected) =
                    input.split_at_checked(input.len().checked_sub(tag_len)?)?;
                (ciphertext.to_vec(), Some(expected))
            }
        };
        if let Some(expected) = expected {
            if tag(&out) != expected {
                return None;
            }
        }
        ctr::Ctr32BE::<Aes>::new_from_slices(key, &counter)
            .unwrap()
            .apply_keystream(&mut out);
        if expected.is_none() {
            let tag = tag(&out);
            out.extend(tag);
        }
        Some(out)
    })
}

fn baseline_encrypt(
    alg: &'static aws_lc_rs::aead::Algorithm,
    key: &[u8],
    nonce: &[u8; 12],
    aad: &[u8],
    plain: &[u8],
) -> (Vec<u8>, [u8; 16]) {
    let k = aws_lc_rs::aead::LessSafeKey::new(aws_lc_rs::aead::UnboundKey::new(alg, key).unwrap());
    let mut cipher = plain.to_vec();
    let tag = k
        .seal_in_place_separate_tag(
            aws_lc_rs::aead::Nonce::assume_unique_for_key(*nonce),
            aws_lc_rs::aead::Aad::from(aad),
            &mut cipher,
        )
        .unwrap();

    let mut tag_array = [0u8; 16];
    tag_array.copy_from_slice(tag.as_ref());
    (cipher, tag_array)
}

fn baseline_decrypt(
    alg: &'static aws_lc_rs::aead::Algorithm,
    key: &[u8],
    nonce: &[u8; 12],
    aad: &[u8],
    mut sealed: Vec<u8>,
) -> Option<Vec<u8>> {
    let k = aws_lc_rs::aead::LessSafeKey::new(aws_lc_rs::aead::UnboundKey::new(alg, key).unwrap());
    k.open_in_place(
        aws_lc_rs::aead::Nonce::assume_unique_for_key(*nonce),
        aws_lc_rs::aead::Aad::from(aad),
        &mut sealed,
    )
    .ok()
    .map(|plain| plain.to_vec())
}

/// AES-GCM through `aead::gcm` with `iv` and tags of `tag_len`, sealing and
/// opening the sealed message tampered with as aws-lc does, and refusing it
/// if it changed.
fn gcm_any<A: gcm::AesGcmAlgorithm<KeyBytes: for<'a> TryFrom<&'a [u8]>>>(
    key: &[u8],
    iv: &[u8],
    tag_len: gcm::TagLength,
    aad: &[u8],
    plain: &[u8],
    edit: &edit::Edit,
) {
    let ours = gcm::Key::<A>::new(&key.try_into().ok().unwrap(), tag_len);
    if iv.is_empty() {
        assert!(gcm::Iv::assume_unique_for_key(iv).is_err());
        assert!(ours.open_in_place(iv, &[aad], &mut [0; 16]).is_err());
        assert_eq!(
            aws_lc_gcm(Op::Seal, key, ours.tag_len(), iv, aad, plain),
            None
        );
        return;
    }

    let sealed = aws_lc_gcm(Op::Seal, key, ours.tag_len(), iv, aad, plain).unwrap();
    for parts in aad_parts(aad, key[0]) {
        let mut ours_sealed = plain.to_vec();
        let unique = gcm::Iv::assume_unique_for_key(iv).unwrap();
        ours.seal_in_place_append_tag(unique, &parts, &mut ours_sealed)
            .unwrap();
        assert_eq!(ours_sealed, sealed);
    }
    assert_eq!(
        Some(&sealed),
        rustcrypto_gcm_any(Op::Seal, key, iv, ours.tag_len(), aad, plain).as_ref()
    );

    // The tag fixes whether an edited message opens, so RustCrypto's GCM
    // must reach aws-lc's verdict.
    let mut tampered = sealed;
    let changed = edit.apply(&mut tampered);
    let theirs = aws_lc_gcm(Op::Open, key, ours.tag_len(), iv, aad, &tampered);
    assert_eq!(
        rustcrypto_gcm_any(Op::Open, key, iv, ours.tag_len(), aad, &tampered),
        theirs
    );
    for parts in aad_parts(aad, key[0]) {
        let mut sealed = tampered.clone();
        let opened = ours
            .open_in_place(iv, &parts, &mut sealed)
            .map(|plain| plain.to_vec());
        assert_eq!(opened.as_ref().ok(), theirs.as_ref());
        match changed {
            true => assert!(opened.is_err()),
            false => assert_eq!(opened.unwrap(), plain),
        }
    }
}

const TAG_LENGTHS: [gcm::TagLength; 7] = [
    gcm::TagLength::Full,
    gcm::TagLength::Truncated120,
    gcm::TagLength::Truncated112,
    gcm::TagLength::Truncated104,
    gcm::TagLength::Truncated96,
    gcm::TagLength::Truncated64,
    gcm::TagLength::Truncated32,
];

enum Op {
    Seal,
    Open,
}

/// aws-lc's AES-GCM output for `input` with tags of `tag_len` bytes, or
/// `None` if it refuses it.
fn aws_lc_gcm(
    op: Op,
    key: &[u8],
    tag_len: usize,
    iv: &[u8],
    aad: &[u8],
    input: &[u8],
) -> Option<Vec<u8>> {
    let mut out = vec![0; input.len() + tag_len];
    let mut out_len = 0;
    // SAFETY: each pointer and length describes a live buffer, and the
    // context is freed once, after its last use.
    let ok = unsafe {
        let aead = match key.len() {
            16 => aws_lc_sys::EVP_aead_aes_128_gcm(),
            24 => aws_lc_sys::EVP_aead_aes_192_gcm(),
            _ => aws_lc_sys::EVP_aead_aes_256_gcm(),
        };
        let ctx = aws_lc_sys::EVP_AEAD_CTX_new(aead, key.as_ptr(), key.len(), tag_len);
        assert!(!ctx.is_null());
        let f = match op {
            Op::Seal => aws_lc_sys::EVP_AEAD_CTX_seal,
            Op::Open => aws_lc_sys::EVP_AEAD_CTX_open,
        };
        let ok = f(
            ctx,
            out.as_mut_ptr(),
            &mut out_len,
            out.len(),
            iv.as_ptr(),
            iv.len(),
            input.as_ptr(),
            input.len(),
            aad.as_ptr(),
            aad.len(),
        );
        aws_lc_sys::EVP_AEAD_CTX_free(ctx);
        ok
    };
    out.truncate(out_len);
    (ok == 1).then_some(out)
}

#[derive(Arbitrary, Debug)]
pub(super) enum Operation {
    /// The first `key_len` bytes of `key`, and the tag length `tag_len`
    /// indexes in [`TAG_LENGTHS`].
    Gcm {
        key: [u8; 32],
        key_len: AesKeyLen,
        iv: Vec<u8>,
        tag_len: u8,
        aad: Vec<u8>,
        plain: Vec<u8>,
    },
    ChaCha20Poly1305 {
        key: [u8; 32],
        nonce: [u8; 12],
        aad: Vec<u8>,
        plain: Vec<u8>,
    },
    Aes128Gcm {
        key: [u8; 16],
        nonce: [u8; 12],
        aad: Vec<u8>,
        plain: Vec<u8>,
    },
    Aes256Gcm {
        key: [u8; 32],
        nonce: [u8; 12],
        aad: Vec<u8>,
        plain: Vec<u8>,
    },
    Aes192Gcm {
        key: [u8; 24],
        nonce: [u8; 12],
        aad: Vec<u8>,
        plain: Vec<u8>,
    },
}

#[derive(Arbitrary, Debug)]
pub(super) enum AesKeyLen {
    Aes128,
    Aes192,
    Aes256,
}

impl AesKeyLen {
    fn bytes(&self) -> usize {
        match self {
            Self::Aes128 => 16,
            Self::Aes192 => 24,
            Self::Aes256 => 32,
        }
    }
}
