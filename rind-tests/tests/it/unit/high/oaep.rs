// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use rind::{
    Error,
    rsa::{legacy::OAEP_SHA1, *},
};

use crate::unit::ct;

const ALGORITHMS: [&OaepAlgorithm; 4] = [&OAEP_SHA1, &OAEP_SHA256, &OAEP_SHA384, &OAEP_SHA512];

#[test]
fn label_preserves_bytes() {
    assert_eq!(OaepLabel::EMPTY, OaepLabel::new(b""));
    const LABEL: OaepLabel<'_> = OaepLabel::new(b"a\0b");
    assert_eq!(LABEL.as_bytes(), b"a\0b");
    assert_eq!(LABEL.as_ref(), b"a\0b");
}

/// Each way a ciphertext can be wrong fails the same way.
#[test]
fn every_failure_is_the_same() {
    let der = include_bytes!("../../../../../rind/src/high/rsa/rsa2048.der");
    let key = DecryptingKey::from_pkcs1(&OAEP_SHA256, der).unwrap();
    let public = key.public_key();
    let ciphertext = public
        .encrypt(b"message", OaepLabel::new(b"label"))
        .unwrap();
    let ciphertext = ciphertext.as_ref();

    let mut flipped = ciphertext.to_vec();
    flipped[100] ^= 1;
    // The DER is a `SEQUENCE` of the modulus, with its sign byte, and
    // the exponent.
    let modulus = &public.as_ref()[9..265];

    for (ciphertext, label) in [
        (ciphertext, OaepLabel::new(b"other")),
        (ciphertext, OaepLabel::EMPTY),
        (&flipped, OaepLabel::new(b"label")),
        (&ciphertext[1..], OaepLabel::new(b"label")),
        (&[ciphertext, &[0]].concat(), OaepLabel::new(b"label")),
        (&[0; 256], OaepLabel::new(b"label")),
        (modulus, OaepLabel::new(b"label")),
        (&[0xff; 256], OaepLabel::new(b"label")),
        (&[], OaepLabel::new(b"label")),
    ] {
        assert_eq!(
            key.decrypt(ciphertext, label).err(),
            Some(Error::DecryptFailed)
        );
    }

    // The same key bound to another hash.
    let other = DecryptingKey::from_pkcs1(&OAEP_SHA384, der).unwrap();
    assert_eq!(
        other.decrypt(ciphertext, OaepLabel::new(b"label")).err(),
        Some(Error::DecryptFailed)
    );

    let plaintext = key.decrypt(ciphertext, OaepLabel::new(b"label")).unwrap();
    let plaintext = ct::public_bytes(plaintext.as_ref());
    assert_eq!(plaintext.as_ref(), b"message");
}

/// Under `admin/ctgrind`, memcheck fails this if encryption branches on
/// or indexes by the message or seed, or decryption by the key or the
/// decrypted value, before its padding is found valid.
#[cfg_attr(not(target_os = "none"), test)]
pub(crate) fn stays_secret() {
    for algorithm in ALGORITHMS {
        let key = DecryptingKey::from_pkcs8(
            algorithm,
            include_bytes!("../../../../../rind/src/high/rsa/rsa2049.pkcs8.der"),
        )
        .unwrap();
        let mut message = [0x5a; 32];
        ct::secret_slice(&mut message);
        let ciphertext = key
            .public_key()
            .encrypt(&message, OaepLabel::new(b"label"))
            .unwrap();

        let plaintext = key
            .decrypt(ciphertext.as_ref(), OaepLabel::new(b"label"))
            .unwrap();
        let plaintext = ct::public_bytes(plaintext.as_ref());
        assert_eq!(plaintext.as_ref(), [0x5a; 32]);

        // Bad padding from a wrong label, a tampered ciphertext, and a
        // value below the modulus that no one encrypted.
        let mut tampered = ciphertext.as_ref().to_vec();
        tampered[1] ^= 1;
        let unencrypted = [&[0][..], &[0x5a; 256]].concat();
        for (ciphertext, label) in [
            (ciphertext.as_ref(), OaepLabel::new(b"other")),
            (&tampered, OaepLabel::new(b"label")),
            (&unencrypted, OaepLabel::new(b"label")),
        ] {
            assert_eq!(
                key.decrypt(ciphertext, label).err(),
                Some(Error::DecryptFailed)
            );
        }
    }
}
