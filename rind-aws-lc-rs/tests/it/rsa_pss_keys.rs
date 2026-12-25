//! RSA public keys for RSASSA-PSS alone, whose `SubjectPublicKeyInfo` names
//! them `id-RSASSA-PSS` (RFC 4055): rind-aws-lc-rs gives each key, and each
//! signature under it, the verdict aws-lc-rs does.

use aws_lc_rs as theirs;
use ours::encoding::{AsDer as _, PublicKeyX509Der};
use ours::signature::RsaPssSaltLength::{Custom, Max};
use rind_aws_lc_rs as ours;
use theirs::encoding::AsDer as _;
use theirs::rsa::RsaPssSaltLength as TheirSalt;
use theirs::signature::KeyPair as _;

const MESSAGE: &[u8] = b"message";

const RSA_ENCRYPTION: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01];
const RSASSA_PSS: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0a];
const MGF1: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x08];
const SHA1: &[u8] = &[0x2b, 0x0e, 0x03, 0x02, 0x1a];
const MD5: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x02, 0x05];
const SHA256: &[u8] = &[0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01];
const SHA384: &[u8] = &[0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x02];
const SHA512: &[u8] = &[0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x03];
const SHA224: &[u8] = &[0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x04];
const SHA512_256: &[u8] = &[0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x06];
const NULL: &[u8] = &[0x05, 0];

/// An algorithm in both crates.
type Algorithm = (
    &'static ours::signature::RsaParameters,
    &'static theirs::signature::RsaParameters,
);

// Indices into `ALGORITHMS`.
const PSS_256: usize = 0;
const PSS_384: usize = 1;
const PSS_512: usize = 2;
/// The longest salt, 222 bytes for a 2048-bit key.
const PSS_256_MAX: usize = 3;
const PSS_256_20: usize = 4;
const PKCS1_256: usize = 5;

const ALGORITHMS: [Algorithm; 6] = [
    (
        &ours::signature::RSA_PSS_2048_8192_SHA256,
        &theirs::signature::RSA_PSS_2048_8192_SHA256,
    ),
    (
        &ours::signature::RSA_PSS_2048_8192_SHA384,
        &theirs::signature::RSA_PSS_2048_8192_SHA384,
    ),
    (
        &ours::signature::RSA_PSS_2048_8192_SHA512,
        &theirs::signature::RSA_PSS_2048_8192_SHA512,
    ),
    (
        &const { ours::signature::RSA_PSS_2048_8192_SHA256.with_pss_salt_length(Max) },
        &const { theirs::signature::RSA_PSS_2048_8192_SHA256.with_pss_salt_length(TheirSalt::Max) },
    ),
    (
        &const { ours::signature::RSA_PSS_2048_8192_SHA256.with_pss_salt_length(Custom(20)) },
        &const {
            theirs::signature::RSA_PSS_2048_8192_SHA256.with_pss_salt_length(TheirSalt::Custom(20))
        },
    ),
    (
        &ours::signature::RSA_PKCS1_2048_8192_SHA256,
        &theirs::signature::RSA_PKCS1_2048_8192_SHA256,
    ),
];

/// The key's PKCS#1 encoding, and its signature for each of [`ALGORITHMS`].
struct Signer {
    pkcs1: Vec<u8>,
    signatures: Vec<Vec<u8>>,
}

impl Signer {
    fn new() -> Self {
        use theirs::signature as sig;
        let key = sig::RsaKeyPair::from_pkcs8(include_bytes!(
            "../aws-lc-rs/data/rsa_test_private_key_2048.p8"
        ))
        .unwrap();
        let encodings: [&'static sig::RsaSignatureEncoding; 6] = [
            &sig::RSA_PSS_SHA256,
            &sig::RSA_PSS_SHA384,
            &sig::RSA_PSS_SHA512,
            &const { sig::RSA_PSS_SHA256.with_pss_salt_length(TheirSalt::Max) },
            &const { sig::RSA_PSS_SHA256.with_pss_salt_length(TheirSalt::Custom(20)) },
            &sig::RSA_PKCS1_SHA256,
        ];
        let signatures = encodings.map(|encoding| {
            let mut signature = vec![0; key.public_modulus_len()];
            key.sign(
                encoding,
                &theirs::rand::SystemRandom::new(),
                MESSAGE,
                &mut signature,
            )
            .unwrap();
            signature
        });
        Self {
            pkcs1: key.public_key().as_ref().to_vec(),
            signatures: signatures.to_vec(),
        }
    }

    /// The key in a `SubjectPublicKeyInfo` for PSS alone, with `params` after
    /// the algorithm's name.
    fn spki(&self, params: &[u8]) -> Vec<u8> {
        spki(RSASSA_PSS, params, &[&[0], &self.pkcs1[..]].concat())
    }

    /// Asserts that `spki` loads if `verifies` is some, then verifies only
    /// those algorithms' signatures, each for its own algorithm, however it
    /// is loaded, and that aws-lc-rs agrees if `compare`. The key loads the
    /// same way where only its numbers are kept, or only encrypt.
    fn check(&self, name: &str, spki: &[u8], verifies: Option<&[usize]>, compare: bool) {
        self.check_unrestricted(name, spki, verifies.is_some());
        if compare {
            assert_eq!(
                theirs::rsa::PublicKey::from_der(spki).is_ok(),
                verifies.is_some(),
                "{name}"
            );
            assert_eq!(
                theirs::rsa::PublicEncryptingKey::from_der(spki).is_ok(),
                verifies.is_some(),
                "{name}"
            );
        }
        for (index, &(our_algorithm, their_algorithm)) in ALGORITHMS.iter().enumerate() {
            let ours = ours::signature::ParsedPublicKey::new(our_algorithm, spki);
            let theirs = theirs::signature::ParsedPublicKey::new(their_algorithm, spki);
            assert_eq!(ours.is_ok(), verifies.is_some(), "{name}: {index}");
            if compare {
                assert_eq!(theirs.is_ok(), verifies.is_some(), "{name}: {index}");
            }
            for (signed, signature) in self.signatures.iter().enumerate() {
                let expected = signed == index && verifies.is_some_and(|all| all.contains(&index));
                let unparsed = ours::signature::UnparsedPublicKey::new(our_algorithm, spki);
                let what = format!("{name}: signature {signed} for {index}");
                assert_eq!(
                    unparsed.verify(MESSAGE, signature).is_ok(),
                    expected,
                    "{what}"
                );
                if let Ok(ours) = &ours {
                    assert_eq!(
                        ours.verify_sig(MESSAGE, signature).is_ok(),
                        expected,
                        "{what}"
                    );
                }
                if compare {
                    let unparsed = theirs::signature::UnparsedPublicKey::new(their_algorithm, spki);
                    assert_eq!(
                        unparsed.verify(MESSAGE, signature).is_ok(),
                        expected,
                        "aws-lc-rs, {what}"
                    );
                }
            }
        }
    }

    /// Asserts that `rsa::PublicKey` and `rsa::PublicEncryptingKey` load
    /// `spki` if `loads`, the first as any other key.
    fn check_unrestricted(&self, name: &str, spki: &[u8], loads: bool) {
        let key = ours::rsa::PublicKey::from_der(spki);
        assert_eq!(key.is_ok(), loads, "{name}");
        if let Ok(key) = key {
            assert_eq!(key.as_ref(), self.pkcs1, "{name}");
        }
        let key = ours::rsa::PublicEncryptingKey::from_der(spki);
        assert_eq!(key.is_ok(), loads, "{name}");
    }
}

/// A DER element tagged `tag` holding `parts` in turn.
fn der(tag: u8, parts: &[&[u8]]) -> Vec<u8> {
    let contents = parts.concat();
    let len = contents.len();
    let header = match len {
        0..=0x7f => vec![tag, len as u8],
        0x80..=0xff => vec![tag, 0x81, len as u8],
        _ => vec![tag, 0x82, (len >> 8) as u8, len as u8],
    };
    [header, contents].concat()
}

fn spki(oid: &[u8], params: &[u8], bits: &[u8]) -> Vec<u8> {
    let algorithm = der(0x30, &[&der(0x06, &[oid]), params]);
    der(0x30, &[&algorithm, &der(0x03, &[bits])])
}

/// `oid` and `params` as an `AlgorithmIdentifier`.
fn algorithm(oid: &[u8], params: &[u8]) -> Vec<u8> {
    der(0x30, &[&der(0x06, &[oid]), params])
}

/// The `hashAlgorithm` field.
fn hash(oid: &[u8]) -> Vec<u8> {
    der(0xa0, &[&algorithm(oid, NULL)])
}

/// The `maskGenAlgorithm` field, for MGF1.
fn mgf1(oid: &[u8]) -> Vec<u8> {
    der(0xa1, &[&algorithm(MGF1, &algorithm(oid, NULL))])
}

/// The `saltLength` field, an `INTEGER` of these bytes.
fn salt(len: &[u8]) -> Vec<u8> {
    der(0xa2, &[&der(0x02, &[len])])
}

fn params(fields: &[&[u8]]) -> Vec<u8> {
    der(0x30, fields)
}

#[test]
fn parameters() {
    let signer = Signer::new();
    let check = |name: &str, params: &[u8], verifies: Option<&[usize]>| {
        signer.check(name, &signer.spki(params), verifies, true);
    };
    let (h256, m256) = (&hash(SHA256)[..], &mgf1(SHA256)[..]);

    check(
        "absent",
        &[],
        Some(&[PSS_256, PSS_384, PSS_512, PSS_256_MAX, PSS_256_20]),
    );
    // Every default, so SHA-1, which no algorithm uses with PSS.
    check("empty", &params(&[]), Some(&[]));
    for (name, oid, len, own) in [
        ("SHA-384", SHA384, 48, PSS_384),
        ("SHA-512", SHA512, 64, PSS_512),
    ] {
        let fields = params(&[&hash(oid), &mgf1(oid), &salt(&[len])]);
        check(name, &fields, Some(&[own]));
    }

    // The key's salt length is the least it takes.
    for (len, verifies) in [
        (&[0][..], &[PSS_256, PSS_256_MAX, PSS_256_20][..]),
        (&[20], &[PSS_256, PSS_256_MAX, PSS_256_20]),
        (&[21], &[PSS_256, PSS_256_MAX]),
        (&[32], &[PSS_256, PSS_256_MAX]),
        (&[33], &[PSS_256_MAX]),
        (&[0, 222], &[PSS_256_MAX]),
        (&[0, 223], &[]),
        (&[0x01, 0x00], &[]),
    ] {
        let name = format!("salt length {len:?}");
        check(&name, &params(&[h256, m256, &salt(len)]), Some(verifies));
    }
    check(
        "default salt length",
        &params(&[h256, m256]),
        Some(&[PSS_256, PSS_256_MAX, PSS_256_20]),
    );
    for len in [
        &[0x01, 0, 0, 0, 0x20][..],
        &[0x7f, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff],
    ] {
        let name = format!("salt length {len:?}");
        check(&name, &params(&[h256, m256, &salt(len)]), Some(&[]));
    }

    // A hash or MGF1 hash that is not the algorithm's.
    for (name, fields) in [
        ("MGF1 defaults to SHA-1", params(&[h256])),
        ("MGF1 with SHA-1", params(&[h256, &mgf1(SHA1)])),
        ("MGF1 with SHA-384", params(&[h256, &mgf1(SHA384)])),
        ("hash defaults to SHA-1", params(&[m256])),
        ("SHA-1", params(&[&hash(SHA1), &mgf1(SHA1)])),
        ("SHA-224", params(&[&hash(SHA224), &mgf1(SHA224)])),
        ("SHA-224 with SHA-256", params(&[&hash(SHA224), m256])),
        ("SHA-384 with SHA-256", params(&[&hash(SHA384), m256])),
    ] {
        check(name, &fields, Some(&[]));
    }

    // Forms of the same parameters that both take.
    let bare_hash = der(0xa0, &[&algorithm(SHA256, &[])]);
    let bare_mgf1 = der(0xa1, &[&algorithm(MGF1, &algorithm(SHA256, &[]))]);
    let trailer = der(0xa3, &[&[0x02, 1, 1]]);
    for (name, fields) in [
        (
            "hashes without NULL",
            params(&[&bare_hash, &bare_mgf1, &salt(&[32])]),
        ),
        (
            "trailerField written out",
            params(&[h256, m256, &salt(&[32]), &trailer]),
        ),
    ] {
        check(name, &fields, Some(&[PSS_256, PSS_256_MAX]));
    }
}

#[test]
fn malformed() {
    let signer = Signer::new();
    let (h256, m256, s32) = (&hash(SHA256)[..], &mgf1(SHA256)[..], &salt(&[32])[..]);
    let trailer = |value: &[u8]| der(0xa3, &[&der(0x02, &[value])]);
    let whole = params(&[h256, m256, s32]);
    let sha256 = algorithm(SHA256, NULL);
    for (name, params) in [
        ("NULL", NULL.to_vec()),
        ("bytes after", [&whole[..], NULL].concat()),
        ("a second SEQUENCE", [&whole[..], &whole].concat()),
        ("SHA-512/256", params(&[&hash(SHA512_256), m256, s32])),
        ("MD5", params(&[&hash(MD5), m256, s32])),
        (
            "MGF1 with SHA-512/256",
            params(&[h256, &mgf1(SHA512_256), s32]),
        ),
        (
            "another mask function",
            params(&[h256, &der(0xa1, &[&algorithm(SHA256, &sha256)]), s32]),
        ),
        (
            "MGF1 without a hash",
            params(&[h256, &der(0xa1, &[&algorithm(MGF1, &[])]), s32]),
        ),
        (
            "MGF1 with NULL",
            params(&[h256, &der(0xa1, &[&algorithm(MGF1, NULL)]), s32]),
        ),
        (
            "bytes after MGF1's hash",
            params(&[
                h256,
                &der(0xa1, &[&algorithm(MGF1, &[&sha256[..], NULL].concat())]),
                s32,
            ]),
        ),
        (
            "a hash with parameters",
            params(&[&der(0xa0, &[&algorithm(SHA256, &[0x02, 1, 1])]), m256]),
        ),
        (
            "bytes after the hash's NULL",
            params(&[&der(0xa0, &[&algorithm(SHA256, &[0x05, 0, 0x05, 0])]), m256]),
        ),
        (
            "bytes after the hash",
            params(&[&der(0xa0, &[&sha256, NULL]), m256]),
        ),
        ("an empty hash", params(&[&der(0xa0, &[]), m256])),
        ("an empty MGF", params(&[h256, &der(0xa1, &[])])),
        (
            "an empty salt length",
            params(&[h256, m256, &der(0xa2, &[])]),
        ),
        (
            "a salt length without bytes",
            params(&[h256, m256, &salt(&[])]),
        ),
        (
            "a negative salt length",
            params(&[h256, m256, &salt(&[0xff])]),
        ),
        (
            "a padded salt length",
            params(&[h256, m256, &salt(&[0, 32])]),
        ),
        (
            "a salt length of nine bytes",
            params(&[h256, m256, &salt(&[0, 0x80, 0, 0, 0, 0, 0, 0, 0])]),
        ),
        (
            "bytes after the salt length",
            params(&[h256, m256, &der(0xa2, &[&[0x02, 1, 32], NULL])]),
        ),
        ("trailerField 2", params(&[h256, m256, s32, &trailer(&[2])])),
        (
            "trailerField 257",
            params(&[h256, m256, s32, &trailer(&[1, 1])]),
        ),
        ("fields out of order", params(&[m256, h256, s32])),
        ("a field twice", params(&[h256, h256, m256, s32])),
        ("a fifth field", params(&[h256, m256, s32, &der(0xa4, &[])])),
        ("an untagged hash", params(&[&sha256, m256, s32])),
        (
            "an indefinite length",
            [&[0x30, 0x80], h256, m256, s32, &[0, 0]].concat(),
        ),
        (
            "a length not in its fewest bytes",
            [&[0x30, 0x81][..], &whole[1..]].concat(),
        ),
    ] {
        signer.check(name, &signer.spki(&params), None, true);
    }

    let nested = spki(RSA_ENCRYPTION, NULL, &[&[0], &signer.pkcs1[..]].concat());
    for (name, bits) in [
        ("no key", vec![]),
        ("an empty key", vec![0]),
        ("unused bits", [&[1], &signer.pkcs1[..]].concat()),
        (
            "bytes after the key",
            [&[0], &signer.pkcs1[..], &[0]].concat(),
        ),
        ("a nested key", [&[0], &nested[..]].concat()),
        ("a nested PSS key", [&[0], &signer.spki(&[])[..]].concat()),
    ] {
        signer.check(name, &spki(RSASSA_PSS, &whole, &bits), None, true);
    }
    let (algorithm, bits) = (
        der(0x30, &[&der(0x06, &[RSASSA_PSS]), &whole]),
        der(0x03, &[&[0], &signer.pkcs1[..]]),
    );
    let longer = der(0x30, &[&algorithm, &bits, NULL]);
    signer.check("an element after the key", &longer, None, true);
    // aws-lc-rs ignores bytes after any `SubjectPublicKeyInfo`.
    let trailing = [&signer.spki(&whole)[..], &[0]].concat();
    signer.check("bytes after", &trailing, None, false);
}

/// Every truncation of a key, and every value of each byte before its
/// modulus, gets aws-lc-rs's verdict.
#[test]
fn truncated_and_changed() {
    let signer = Signer::new();
    let (our_algorithm, their_algorithm) = ALGORITHMS[PSS_256];
    let agree = |spki: &[u8]| {
        let ours = ours::signature::ParsedPublicKey::new(our_algorithm, spki);
        let theirs = theirs::signature::ParsedPublicKey::new(their_algorithm, spki);
        assert_eq!(ours.is_ok(), theirs.is_ok(), "{spki:02x?}");
        if let (Ok(ours), Ok(theirs)) = (ours, theirs) {
            let signature = &signer.signatures[PSS_256];
            let ours = ours.verify_sig(MESSAGE, signature).is_ok();
            assert_eq!(
                ours,
                theirs.verify_sig(MESSAGE, signature).is_ok(),
                "{spki:02x?}"
            );
            return Some(ours);
        }
        None
    };

    let trailer = der(0xa3, &[&[0x02, 1, 1]]);
    let fields = params(&[&hash(SHA256), &mgf1(SHA256), &salt(&[32]), &trailer]);
    let key = signer.spki(&fields);
    assert_eq!(agree(&key), Some(true));
    for len in 0..key.len() {
        assert_eq!(agree(&key[..len]), None, "{len}");
    }

    // The modulus is what follows the last header, before e's five bytes.
    let modulus = key.len() - 5 - 257;
    let algorithm_oid = key
        .windows(RSASSA_PSS.len())
        .position(|window| window == RSASSA_PSS)
        .unwrap();
    let last_arc = algorithm_oid + RSASSA_PSS.len() - 1;
    let mut loaded = 0;
    for at in 0..modulus {
        for value in 0..=u8::MAX {
            // Under `rsaEncryption` and `id-RSAES-OAEP`, aws-lc-rs ignores the
            // parameters and rind does not.
            if at == last_arc && matches!(value, 1 | 7) {
                continue;
            }
            let mut changed = key.clone();
            changed[at] = value;
            loaded += usize::from(agree(&changed).is_some());
        }
    }
    // The key itself, once for each byte, and others such as other hashes.
    assert!(loaded > modulus, "{loaded}");
}

/// Keys OpenSSL made, each with its signature over "message" with SHA-256,
/// a 32-byte salt, and the key's MGF1 hash, or SHA-256 if it has no
/// parameters.
#[test]
fn openssl() {
    macro_rules! fixture {
        ($name:literal) => {
            (
                &include_bytes!(concat!("../data/rsa-pss/", $name, ".der"))[..],
                &include_bytes!(concat!("../data/rsa-pss/", $name, ".sig"))[..],
            )
        };
    }
    let (our_algorithm, their_algorithm) = ALGORITHMS[PSS_256];
    for (spki, signature) in [fixture!("absent"), fixture!("sha256")] {
        ours::signature::UnparsedPublicKey::new(our_algorithm, spki)
            .verify(MESSAGE, signature)
            .unwrap();
        theirs::signature::UnparsedPublicKey::new(their_algorithm, spki)
            .verify(MESSAGE, signature)
            .unwrap();
        let mut wrong = signature.to_vec();
        wrong[9] ^= 1;
        let key = ours::signature::ParsedPublicKey::new(our_algorithm, spki).unwrap();
        assert!(key.verify_sig(MESSAGE, &wrong).is_err());
        assert!(key.verify_sig(b"another", signature).is_err());

        // The key keeps its bytes, but neither crate encodes it again, since
        // that would lose what restricts it.
        let theirs = theirs::signature::ParsedPublicKey::new(their_algorithm, spki).unwrap();
        assert_eq!(key.as_ref(), spki);
        let encoded: Result<PublicKeyX509Der<'static>, _> = key.as_der();
        assert!(encoded.is_err());
        let encoded: Result<theirs::encoding::PublicKeyX509Der<'static>, _> = theirs.as_der();
        assert!(encoded.is_err());
    }

    // Its MGF1 hash is not the algorithm's.
    let (spki, signature) = fixture!("sha256-mgf1-sha384");
    let key = ours::signature::ParsedPublicKey::new(our_algorithm, spki).unwrap();
    assert!(key.verify_sig(MESSAGE, signature).is_err());
    let key = theirs::signature::ParsedPublicKey::new(their_algorithm, spki).unwrap();
    assert!(key.verify_sig(MESSAGE, signature).is_err());
}

/// What each crate does with a key for PSS alone that it has loaded as an
/// `rsa::PublicKey`, which forgets the restriction, or as an
/// `rsa::PublicEncryptingKey`, which can then do nothing.
macro_rules! loaded_without_parameters {
    ($c:ident, $spki:expr, $signature:expr) => {{
        use $c::encoding::{AsDer as _, PublicKeyX509Der};
        use $c::rsa::{
            OAEP_SHA256_MGF1SHA256, OaepPublicEncryptingKey, PublicEncryptingKey, PublicKey,
        };

        let key = PublicKey::from_der($spki).unwrap();
        let encoded: PublicKeyX509Der<'static> = key.as_der().unwrap();
        let verified = [key.as_ref(), encoded.as_ref()].map(|key| {
            $c::signature::UnparsedPublicKey::new(&$c::signature::RSA_PKCS1_2048_8192_SHA256, key)
                .verify(MESSAGE, $signature)
                .is_ok()
        });

        let encrypting = PublicEncryptingKey::from_der($spki).unwrap();
        let der: Result<PublicKeyX509Der<'static>, _> = encrypting.as_der();
        let sizes = (encrypting.key_size_bytes(), encrypting.key_size_bits());
        let oaep = OaepPublicEncryptingKey::new(encrypting.clone()).unwrap();
        let encrypted = oaep
            .encrypt(&OAEP_SHA256_MGF1SHA256, b"secret", &mut [0; 256], None)
            .is_ok();
        (
            key.as_ref().to_vec(),
            encoded.as_ref().to_vec(),
            verified,
            der.is_ok(),
            sizes,
            encrypted,
        )
    }};
}

#[test]
fn loaded_without_the_restriction() {
    let signer = Signer::new();
    let whole = params(&[&hash(SHA256), &mgf1(SHA256), &salt(&[32])]);
    for params in [&[][..], &whole] {
        let spki = signer.spki(params);
        let signature = &signer.signatures[PKCS1_256];
        let ours = loaded_without_parameters!(ours, &spki, signature);
        let theirs = loaded_without_parameters!(theirs, &spki, signature);
        assert_eq!(ours, theirs);
        assert_eq!(ours.0, signer.pkcs1);
        assert_eq!(ours.2, [true; 2]);
        assert_eq!((ours.3, ours.4, ours.5), (false, (256, 2048), false));
        // Only a PKCS#1 `RSAPublicKey` has its length read.
        assert!(ours::signature::RsaParameters::public_modulus_len(&spki).is_err());
        assert!(theirs::signature::RsaParameters::public_modulus_len(&spki).is_err());
    }
}
