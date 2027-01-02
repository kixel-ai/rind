#![no_main]

//! RSA-OAEP decryption against aws-lc-rs's and RustCrypto's, of ciphertexts
//! aws-lc-rs encrypted and the fuzzer tampered with, and their decryption of
//! what rind encrypts.
//!
//! All three load the same key, so for every ciphertext they must agree on
//! whether it decrypts and to what. The first byte picks the algorithm, and
//! the rest is the message, the label, the edit, and then the key.

use std::sync::LazyLock;

use aws_lc_rs::rsa::{self as theirs, OaepPrivateDecryptingKey, OaepPublicEncryptingKey};
use libfuzzer_sys::arbitrary::{self, Arbitrary, Unstructured};
use libfuzzer_sys::fuzz_target;
use rind::rsa as ours;
use rsa::pkcs8::DecodePrivateKey;
use sha2::digest::{Digest, FixedOutputReset};

mod edit;

/// The test keys, the first the only one older corpora pick.
const PKCS8: [&[u8]; 4] = [
    include_bytes!("../../rind/src/high/rsa/rsa2048.pkcs8.der"),
    include_bytes!("../../rind/src/high/rsa/rsa3072.pkcs8.der"),
    include_bytes!("../../rind/src/high/rsa/rsa4096.pkcs8.der"),
    // A modulus one bit over a whole number of bytes.
    include_bytes!("../../rind/src/high/rsa/rsa2049.pkcs8.der"),
];

/// Each side's algorithms, ours bound to our key, and RustCrypto's
/// decryption under the same hash for the label and MGF1.
const ALGORITHMS: [(&ours::OaepAlgorithm, &theirs::OaepAlgorithm, Independent); 4] = [
    (
        &ours::legacy::OAEP_SHA1,
        &theirs::OAEP_SHA1_MGF1SHA1,
        rustcrypto::<sha1::Sha1>,
    ),
    (
        &ours::OAEP_SHA256,
        &theirs::OAEP_SHA256_MGF1SHA256,
        rustcrypto::<sha2::Sha256>,
    ),
    (
        &ours::OAEP_SHA384,
        &theirs::OAEP_SHA384_MGF1SHA384,
        rustcrypto::<sha2::Sha384>,
    ),
    (
        &ours::OAEP_SHA512,
        &theirs::OAEP_SHA512_MGF1SHA512,
        rustcrypto::<sha2::Sha512>,
    ),
];

/// RustCrypto's decryption of a ciphertext under a label, or `None` if it
/// refuses it.
type Independent = fn(&rsa::PrivateKey, &[u8], &[u8]) -> Option<Vec<u8>>;

fn rustcrypto<D: Digest + FixedOutputReset>(
    key: &rsa::PrivateKey,
    ciphertext: &[u8],
    label: &[u8],
) -> Option<Vec<u8>> {
    key.decrypt(rsa::Oaep::<D>::new_with_label(label), ciphertext)
        .ok()
}

/// One key on each side, ours for each of [`ALGORITHMS`].
type Keys = (
    [ours::DecryptingKey; 4],
    OaepPrivateDecryptingKey,
    OaepPublicEncryptingKey,
    rsa::PrivateKey,
);

static KEYS: LazyLock<[Keys; PKCS8.len()]> = LazyLock::new(|| {
    PKCS8.map(|pkcs8| {
        let theirs = theirs::PrivateDecryptingKey::from_pkcs8(pkcs8).unwrap();
        let public = OaepPublicEncryptingKey::new(theirs.public_key()).unwrap();
        (
            ALGORITHMS
                .map(|(algorithm, ..)| ours::DecryptingKey::from_pkcs8(algorithm, pkcs8).unwrap()),
            OaepPrivateDecryptingKey::new(theirs).unwrap(),
            public,
            rsa::PrivateKey::from_pkcs8_der(pkcs8).unwrap(),
        )
    })
});

#[derive(Arbitrary, Debug)]
struct Input {
    algorithm: u8,
    message: Vec<u8>,
    label: Vec<u8>,
    edit: edit::Edit,
}

// The key comes last, so corpora from before there was a choice still decode
// alike: with no bytes left, it is the first.
fuzz_target!(|data: &[u8]| {
    let Ok((input, key)) = <(Input, u8)>::arbitrary(&mut Unstructured::new(data)) else {
        return;
    };
    let index = usize::from(input.algorithm % 4);
    let (_, theirs_algorithm, independent) = ALGORITHMS[index];
    let (ours, theirs, public, independent_key) = &KEYS[usize::from(key) % PKCS8.len()];
    let ours = &ours[index];

    let message = &input.message[..input
        .message
        .len()
        .min(public.max_plaintext_size(theirs_algorithm))];
    let mut ciphertext = vec![0; public.ciphertext_size()];
    public
        .encrypt(
            theirs_algorithm,
            message,
            &mut ciphertext,
            Some(&input.label),
        )
        .unwrap();
    let changed = input.edit.apply(&mut ciphertext);

    let mut plaintext = vec![0; theirs.min_output_size()];
    let expected = theirs
        .decrypt(
            theirs_algorithm,
            &ciphertext,
            &mut plaintext,
            Some(&input.label),
        )
        .ok();
    assert_eq!(
        independent(independent_key, &ciphertext, &input.label).as_deref(),
        expected.as_deref()
    );
    match ours.decrypt(&ciphertext, rind::rsa::OaepLabel::new(&input.label)) {
        Ok(ours) => assert_eq!(Some(ours.as_ref()), expected.as_deref()),
        Err(e) => {
            assert_eq!(e, rind::Error::DecryptFailed);
            assert_eq!(expected, None);
        }
    }
    if !changed {
        assert_eq!(expected.as_deref(), Some(message));
    }

    // Both decrypt what rind encrypts, and it refuses a longer message than
    // aws-lc-rs takes, as RFC 8017's `k - 2hLen - 2` has it.
    let encrypting = ours.public_key();
    assert_eq!(
        encrypting.max_message_len(),
        public.max_plaintext_size(theirs_algorithm)
    );
    let label = rind::rsa::OaepLabel::new(&input.label);
    match encrypting.encrypt(&input.message, label) {
        Ok(ciphertext) => {
            assert_eq!(message, input.message);
            let mut plaintext = vec![0; theirs.min_output_size()];
            let theirs = theirs.decrypt(
                theirs_algorithm,
                ciphertext.as_ref(),
                &mut plaintext,
                Some(&input.label),
            );
            assert_eq!(theirs.ok().as_deref(), Some(message));
            assert_eq!(
                independent(independent_key, ciphertext.as_ref(), &input.label).as_deref(),
                Some(message)
            );
        }
        Err(e) => {
            assert!(message.len() < input.message.len(), "{e:?}");
            assert_eq!(e, rind::Error::WrongLength);
        }
    }
});
