//! Calls the provider's components directly, for edges a handshake between
//! well-behaved peers never reaches.

use dimpl::crypto::{
    Aad, Buf, CryptoProvider, HashAlgorithm, NamedGroup, Nonce, SignatureAlgorithm, TmpBuf,
    aws_lc_rs,
};
use dimpl::{CryptoError, CryptoOperation};

fn rind() -> CryptoProvider {
    rind_dimpl::default_provider()
}

fn certificate(algorithm: &'static rcgen::SignatureAlgorithm) -> (Vec<u8>, Vec<u8>) {
    let key = rcgen::KeyPair::generate_for(algorithm).unwrap();
    let cert = rcgen::CertificateParams::new(Vec::<String>::new())
        .unwrap()
        .self_signed(&key)
        .unwrap();
    (cert.der().to_vec(), key.serialize_der())
}

#[test]
fn prefers_chacha20_without_aes_hardware() {
    // CI runs armv7 on a CPU model with the crypto extension and one without,
    // and aarch64 and x86_64 with AES hardware and with it denied, and names
    // which, so both orders are checked.
    let expected = match cfg!(target_arch = "x86_64") {
        true => std::env::var_os("RIND_TEST_X86_AES_HARDWARE"),
        false => std::env::var_os("RIND_TEST_ARM_CRYPTO_EXT"),
    };
    if let Some(expected) = expected {
        assert_eq!(rind::cpu::has_aes_hardware(), expected == "1");
    }

    use dimpl::crypto::{Dtls12CipherSuite as Dtls12, Dtls13CipherSuite as Dtls13};
    let mut dtls12 = vec![
        Dtls12::ECDHE_ECDSA_AES128_GCM_SHA256,
        Dtls12::ECDHE_ECDSA_AES256_GCM_SHA384,
        Dtls12::ECDHE_ECDSA_CHACHA20_POLY1305_SHA256,
    ];
    let mut dtls13 = vec![
        Dtls13::AES_128_GCM_SHA256,
        Dtls13::AES_256_GCM_SHA384,
        Dtls13::CHACHA20_POLY1305_SHA256,
    ];
    if !rind::cpu::has_aes_hardware() {
        dtls12.rotate_right(1);
        dtls13.rotate_right(1);
    }

    let provider = rind();
    assert_eq!(
        provider
            .cipher_suites
            .iter()
            .map(|s| s.suite())
            .collect::<Vec<_>>(),
        dtls12
    );
    assert_eq!(
        provider
            .dtls13_cipher_suites
            .iter()
            .map(|s| s.suite())
            .collect::<Vec<_>>(),
        dtls13
    );
}

#[test]
fn record_number_masks_match_aws_lc() {
    let aws_lc = aws_lc_rs::default_provider();
    for suite in rind().dtls13_cipher_suites {
        let reference = aws_lc
            .dtls13_cipher_suites
            .iter()
            .find(|s| s.suite() == suite.suite())
            .unwrap();
        let key: Vec<u8> = (0..suite.key_len() as u8).collect();
        // The all-ones sample puts ChaCha20's block counter at its maximum.
        for sample in [[0u8; 16], [0xff; 16], *b"0123456789abcdef"] {
            // aws-lc-rs fills only the five bytes QUIC uses for ChaCha20;
            // dimpl masks at most a two-byte sequence number.
            assert_eq!(
                suite.encrypt_sn(&key, &sample)[..5],
                reference.encrypt_sn(&key, &sample)[..5],
                "{:?} {sample:?}",
                suite.suite()
            );
        }
    }
}

#[test]
fn records_are_rejected_when_short_or_altered() {
    let provider = rind();
    for suite in provider.dtls13_cipher_suites {
        let label = format!("{:?}", suite.suite());
        let key = vec![7u8; suite.key_len()];
        let nonce = Nonce([1; 12]);
        let mut cipher = suite.create_cipher(&key).unwrap();

        let mut record = Buf::new();
        record.extend_from_slice(b"record");
        cipher
            .encrypt(&mut record, Aad(Default::default()), nonce)
            .unwrap();
        assert_eq!(record.len(), 6 + 16, "{label}");

        let mut opened = record.to_vec();
        let mut buf = TmpBuf::new(&mut opened);
        cipher
            .decrypt(&mut buf, Aad(Default::default()), nonce)
            .unwrap();
        assert_eq!(buf.as_ref(), b"record", "{label}");

        for i in [0, record.len() - 1] {
            let mut altered = record.to_vec();
            altered[i] ^= 1;
            let mut buf = TmpBuf::new(&mut altered);
            assert_eq!(
                cipher.decrypt(&mut buf, Aad(Default::default()), nonce),
                Err(CryptoError::OperationFailed(CryptoOperation::Decrypt)),
                "{label} byte {i}"
            );
        }

        let mut short = [0u8; 15];
        let mut buf = TmpBuf::new(&mut short);
        assert_eq!(
            cipher.decrypt(&mut buf, Aad(Default::default()), nonce),
            Err(CryptoError::CiphertextTooShort {
                minimum: 16,
                actual: 15
            }),
            "{label}"
        );
    }
}

#[test]
fn cipher_keys_of_the_wrong_length_are_refused() {
    let provider = rind();
    for suite in provider.dtls13_cipher_suites {
        // An AES-128 suite must not quietly run AES-256, nor the reverse.
        for len in [0, 15, 16, 24, 32, 33] {
            if len == suite.key_len() {
                continue;
            }
            assert!(
                suite.create_cipher(&vec![0; len]).is_err(),
                "{:?} accepted a {len}-byte key",
                suite.suite()
            );
        }
    }
}

#[test]
fn invalid_key_shares_are_refused() {
    let mut off_curve = vec![0x04];
    off_curve.extend_from_slice(&[0; 64]);
    let mut compressed = vec![0x02];
    compressed.extend_from_slice(&[0x11; 32]);

    let cases: [(NamedGroup, &[u8]); 6] = [
        // A low-order point makes the shared secret zero.
        (NamedGroup::X25519, &[0; 32]),
        (NamedGroup::X25519, &[9; 31]),
        (NamedGroup::Secp256r1, &off_curve),
        (NamedGroup::Secp256r1, &compressed),
        (NamedGroup::Secp384r1, &off_curve),
        (NamedGroup::Secp384r1, &[]),
    ];
    let provider = rind();
    for (group, peer) in cases {
        let kx = provider
            .kx_groups
            .iter()
            .find(|kx| kx.name() == group)
            .unwrap();
        let exchange = kx.start_exchange(Buf::new()).unwrap();
        assert_eq!(
            exchange.complete(peer, &mut Buf::new()),
            Err(CryptoError::InvalidPublicKey(group)),
            "{group:?} {peer:?}"
        );
    }
}

fn accepts(provider: &CryptoProvider, group: NamedGroup, share: &[u8]) -> bool {
    provider
        .kx_groups
        .iter()
        .find(|kx| kx.name() == group)
        .unwrap()
        .start_exchange(Buf::new())
        .unwrap()
        .complete(share, &mut Buf::new())
        .is_ok()
}

/// rind-dimpl's public key and the secret it agrees on with `share`, if it
/// takes it.
fn agree(group: NamedGroup, share: &[u8]) -> Option<(Vec<u8>, Vec<u8>)> {
    let provider = rind();
    let kx = provider.kx_groups.iter().find(|kx| kx.name() == group);
    let exchange = kx.unwrap().start_exchange(Buf::new()).unwrap();
    let ours = exchange.pub_key().to_vec();
    let mut secret = Buf::new();
    exchange.complete(share, &mut secret).ok()?;
    Some((ours, secret.into_vec()))
}

/// `point`, an uncompressed NIST point, in SEC1 compressed form.
fn compress(point: &[u8]) -> Vec<u8> {
    let (x, y) = point[1..].split_at(point.len() / 2);
    let mut compressed = vec![2 | (y[y.len() - 1] & 1)];
    compressed.extend_from_slice(x);
    compressed
}

/// `point`, an uncompressed NIST point, in X9.62 hybrid form: prefix `0x06`
/// or `0x07` by `y`'s parity, then both coordinates.
fn hybrid(point: &[u8]) -> Vec<u8> {
    let mut hybrid = point.to_vec();
    hybrid[0] = 6 | (point[point.len() - 1] & 1);
    hybrid
}

/// `key` in a DER `SubjectPublicKeyInfo` with `spki`'s `AlgorithmIdentifier`.
fn rewrap(spki: &[u8], key: &[u8]) -> Vec<u8> {
    let mut body = spki[2..4 + usize::from(spki[3])].to_vec();
    body.extend([0x03, u8::try_from(key.len() + 1).unwrap(), 0]);
    body.extend_from_slice(key);
    let mut der = vec![0x30, u8::try_from(body.len()).unwrap()];
    der.extend(body);
    der
}

/// A peer's NIST share in each form aws-lc-rs reads, uncompressed,
/// compressed, or hybrid, raw or in a `SubjectPublicKeyInfo` with or without
/// bytes after it: rind-dimpl takes each, as dimpl's aws-lc-rs provider does,
/// and agrees on the secret RustCrypto's ECDH computes. A hybrid prefix
/// naming the other `y` is refused by both.
#[test]
fn nist_share_forms_match_aws_lc_and_rustcrypto() {
    use p256::pkcs8::EncodePublicKey;

    /// A curve, the peer's uncompressed point and `SubjectPublicKeyInfo`,
    /// and its ECDH with rind-dimpl's public key.
    type Peer = (
        NamedGroup,
        Box<[u8]>,
        Vec<u8>,
        Box<dyn Fn(&[u8]) -> Vec<u8>>,
    );
    let p256_key = p256::SecretKey::from_slice(&[7; 32]).unwrap();
    let p384_key = p384::SecretKey::from_slice(&[7; 48]).unwrap();
    let peers: [Peer; 2] = [
        (
            NamedGroup::Secp256r1,
            p256_key.public_key().to_sec1_bytes(),
            p256_key
                .public_key()
                .to_public_key_der()
                .unwrap()
                .into_vec(),
            Box::new(move |ours| {
                let ours = p256::PublicKey::from_sec1_bytes(ours).unwrap();
                let secret =
                    p256::ecdh::diffie_hellman(p256_key.to_nonzero_scalar(), ours.as_affine());
                secret.raw_secret_bytes().to_vec()
            }),
        ),
        (
            NamedGroup::Secp384r1,
            p384_key.public_key().to_sec1_bytes(),
            p384_key
                .public_key()
                .to_public_key_der()
                .unwrap()
                .into_vec(),
            Box::new(move |ours| {
                let ours = p384::PublicKey::from_sec1_bytes(ours).unwrap();
                let secret =
                    p384::ecdh::diffie_hellman(p384_key.to_nonzero_scalar(), ours.as_affine());
                secret.raw_secret_bytes().to_vec()
            }),
        ),
    ];
    let aws = aws_lc_rs::default_provider();
    for (group, point, spki, theirs) in peers {
        assert_eq!(point[0], 0x04);
        assert_eq!(rewrap(&spki, &point), spki);
        let mut shares = Vec::new();
        for raw in [point.to_vec(), compress(&point), hybrid(&point)] {
            let wrapped = rewrap(&spki, &raw);
            let trailing = [&wrapped[..], &[0x30, 0x00, 0xff]].concat();
            shares.extend([raw, wrapped, trailing]);
        }
        for share in &shares {
            assert!(accepts(&aws, group, share), "{group:?} {share:02x?}");
            let (ours, secret) = agree(group, share).expect("rind-dimpl takes the share");
            assert_eq!(secret, theirs(&ours), "{group:?} {share:02x?}");
        }

        let mut other_y = hybrid(&point);
        other_y[0] ^= 1;
        for share in [rewrap(&spki, &other_y), other_y] {
            assert!(!accepts(&aws, group, &share), "{group:?} {share:02x?}");
            assert!(agree(group, &share).is_none(), "{group:?} {share:02x?}");
        }
    }
}

/// Every malformed neighbour of a fresh compressed or hybrid NIST share, and
/// of a `0x05` one, gets the same verdict from rind-dimpl as from dimpl's
/// aws-lc-rs provider: the other `y`, `x` all ones (at least the field prime),
/// a flipped `x` bit, an off-curve `y`, one byte short or long, prefix
/// `0x05`, and the point at infinity alone or padded.
#[test]
fn nist_share_edges_match_aws_lc() {
    let aws = aws_lc_rs::default_provider();
    let rind = rind();
    for group in [NamedGroup::Secp256r1, NamedGroup::Secp384r1] {
        let kx = aws.kx_groups.iter().find(|kx| kx.name() == group).unwrap();
        let point = kx.start_exchange(Buf::new()).unwrap().pub_key().to_vec();
        let field = (point.len() - 1) / 2;
        let mut bases = vec![compress(&point), hybrid(&point)];
        let mut share = point.clone();
        share[0] = 0x05;
        bases.push(share);
        let mut shares = vec![vec![], vec![0], vec![0; point.len()]];
        for share in &bases {
            let mut x_max = share.clone();
            x_max[1..=field].fill(0xff);
            let mut x_flip = share.clone();
            x_flip[field] ^= 1;
            let mut other_y = share.clone();
            other_y[0] ^= 1;
            let mut long = share.clone();
            long.push(0);
            shares.extend([
                x_max,
                x_flip,
                other_y,
                long,
                share[..share.len() - 1].to_vec(),
            ]);
            if share.len() == point.len() {
                let mut off_curve = share.clone();
                off_curve[share.len() - 2] ^= 1;
                shares.push(off_curve);
            }
        }
        shares.extend(bases);
        for share in shares {
            assert_eq!(
                accepts(&rind, group, &share),
                accepts(&aws, group, &share),
                "{group:?} {share:02x?}"
            );
        }
    }
}

/// A share in a `SubjectPublicKeyInfo`, which aws-lc-rs tries before the raw
/// key: rind-dimpl agrees on aws-lc-rs's secret with it, with or without bytes
/// after it, and refuses a malformed one, or one naming another group, as
/// dimpl's aws-lc-rs provider does. X25519 reads a 32-byte share raw when the
/// `SubjectPublicKeyInfo` it starts with holds no 32-byte key.
#[test]
fn spki_shares_match_aws_lc() {
    use ::aws_lc_rs::agreement::{self, PrivateKey, UnparsedPublicKey};
    use ::aws_lc_rs::encoding::AsDer;

    let aws = aws_lc_rs::default_provider();
    let peers = [
        (NamedGroup::X25519, &agreement::X25519),
        (NamedGroup::Secp256r1, &agreement::ECDH_P256),
        (NamedGroup::Secp384r1, &agreement::ECDH_P384),
    ]
    .map(|(group, algorithm)| {
        let private = PrivateKey::generate(algorithm).unwrap();
        let public = private.compute_public_key().unwrap();
        let spki = AsDer::as_der(&public).unwrap().as_ref().to_vec();
        (group, algorithm, private, spki)
    });
    for (group, algorithm, private, spki) in &peers {
        let group = *group;
        let trailing = [&spki[..], &[0x05, 0x00]].concat();
        for share in [spki, &trailing] {
            let (ours, secret) = agree(group, share).expect("rind-dimpl takes the share");
            let theirs = agreement::agree(
                private,
                UnparsedPublicKey::new(algorithm, &ours),
                (),
                |secret| Ok(secret.to_vec()),
            );
            assert_eq!(Ok(secret), theirs, "{group:?} {share:02x?}");
        }

        let bit_string = 4 + usize::from(spki[3]);
        let mut padded = spki.clone();
        padded[bit_string + 2] = 1;
        let mut inner = spki.clone();
        inner[1] += 1;
        inner.push(0);
        let mut long_form = vec![0x30, 0x81];
        long_form.extend_from_slice(&spki[1..]);
        let mut shares = vec![
            (spki.clone(), true),
            (trailing, true),
            (spki[..spki.len() - 1].to_vec(), false),
            (padded, false),
            (inner, false),
            (long_form, false),
        ];
        for (other, _, _, other_spki) in &peers {
            shares.push((other_spki.clone(), *other == group));
        }
        if group == NamedGroup::X25519 {
            let params = [
                0x30, 0, 0x30, 0x07, 0x06, 0x03, 0x2b, 0x65, 0x6e, 0x05, 0x00,
            ];
            shares.push((rewrap(&params, &spki[12..]), false));
            let mut raw = vec![0x30, 0x0b];
            raw.extend_from_slice(&spki[2..9]);
            raw.extend([0x03, 0x02, 0x00]);
            raw.resize(32, 9);
            shares.push((raw, true));
        }
        let rind = rind();
        for (share, accepted) in shares {
            assert_eq!(
                accepts(&aws, group, &share),
                accepted,
                "{group:?} {share:02x?}"
            );
            assert_eq!(
                accepts(&rind, group, &share),
                accepted,
                "{group:?} {share:02x?}"
            );
        }
    }
}

#[test]
fn signatures_are_checked_against_the_certificate() {
    let provider = rind();
    let (cert, key) = certificate(&rcgen::PKCS_ECDSA_P256_SHA256);
    let mut key = provider.key_provider.load_private_key(&key).unwrap();
    let mut signature = Buf::new();

    // A key signs only with the hash it was loaded for.
    assert_eq!(key.supported_hash_algorithms(), [HashAlgorithm::SHA256]);
    assert_eq!(
        key.sign(b"transcript", HashAlgorithm::SHA384, &mut signature),
        Err(CryptoError::SigningKeyHashMismatch {
            key_hash: HashAlgorithm::SHA256,
            requested: HashAlgorithm::SHA384,
        })
    );
    key.sign(b"transcript", HashAlgorithm::SHA256, &mut signature)
        .unwrap();

    let verify = |cert: &[u8], data: &[u8], signature: &[u8], hash, algorithm| {
        provider
            .signature_verification
            .verify_signature(cert, data, signature, hash, algorithm)
    };
    let ecdsa = SignatureAlgorithm::ECDSA;
    verify(
        &cert,
        b"transcript",
        &signature,
        HashAlgorithm::SHA256,
        ecdsa,
    )
    .unwrap();

    let failed = |hash| {
        Err(CryptoError::SignatureVerificationFailed {
            signature: ecdsa,
            hash,
            group: NamedGroup::Secp256r1,
        })
    };
    assert_eq!(
        verify(&cert, b"other", &signature, HashAlgorithm::SHA256, ecdsa),
        failed(HashAlgorithm::SHA256)
    );
    assert_eq!(
        verify(
            &cert,
            b"transcript",
            &signature,
            HashAlgorithm::SHA384,
            ecdsa
        ),
        failed(HashAlgorithm::SHA384)
    );
    let mut altered = signature.to_vec();
    *altered.last_mut().unwrap() ^= 1;
    assert_eq!(
        verify(&cert, b"transcript", &altered, HashAlgorithm::SHA256, ecdsa),
        failed(HashAlgorithm::SHA256)
    );

    assert_eq!(
        verify(
            &cert,
            b"transcript",
            &signature,
            HashAlgorithm::SHA512,
            ecdsa
        ),
        Err(CryptoError::UnsupportedSignatureVerification {
            signature: ecdsa,
            hash: HashAlgorithm::SHA512,
            group: NamedGroup::Secp256r1,
        })
    );
    assert_eq!(
        verify(
            &cert,
            b"transcript",
            &signature,
            HashAlgorithm::SHA256,
            SignatureAlgorithm::RSA
        ),
        Err(CryptoError::UnsupportedSignatureAlgorithm(
            SignatureAlgorithm::RSA
        ))
    );
    assert_eq!(
        verify(
            &cert[1..],
            b"transcript",
            &signature,
            HashAlgorithm::SHA256,
            ecdsa
        ),
        Err(CryptoError::CertificateParseFailed)
    );
    let (ed25519, _) = certificate(&rcgen::PKCS_ED25519);
    assert_eq!(
        verify(
            &ed25519,
            b"transcript",
            &signature,
            HashAlgorithm::SHA256,
            ecdsa
        ),
        Err(CryptoError::UnsupportedPublicKeyAlgorithm)
    );
}

#[test]
fn only_ecdsa_keys_load() {
    let provider = rind();
    let (_, ed25519) = certificate(&rcgen::PKCS_ED25519);
    let (_, p256) = certificate(&rcgen::PKCS_ECDSA_P256_SHA256);
    let pem = rcgen::KeyPair::try_from(p256.as_slice())
        .unwrap()
        .serialize_pem();
    assert!(
        provider
            .key_provider
            .load_private_key(pem.as_bytes())
            .is_ok()
    );

    for (key, what) in [
        (&ed25519[..], "Ed25519"),
        (&pem.as_bytes()[..pem.len() - 30], "truncated PEM"),
        (&p256[..p256.len() - 1], "truncated"),
        (&[], "empty"),
    ] {
        assert_eq!(
            provider.key_provider.load_private_key(key).err(),
            Some(CryptoError::InvalidPrivateKey),
            "{what}"
        );
    }
}

#[test]
fn ecdsa_key_encodings_load_as_aws_lc() {
    use ::aws_lc_rs::encoding::AsDer;
    use ::aws_lc_rs::signature::{
        ECDSA_P256_SHA256_ASN1_SIGNING, ECDSA_P384_SHA384_ASN1_SIGNING, EcdsaKeyPair,
    };

    let reference = aws_lc_rs::default_provider();
    let lf = pem::EncodeConfig::new().set_line_ending(pem::LineEnding::LF);
    for (algorithm, signing) in [
        (
            &rcgen::PKCS_ECDSA_P256_SHA256,
            &ECDSA_P256_SHA256_ASN1_SIGNING,
        ),
        (
            &rcgen::PKCS_ECDSA_P384_SHA384,
            &ECDSA_P384_SHA384_ASN1_SIGNING,
        ),
    ] {
        let (_, pkcs8) = certificate(algorithm);
        let sec1 = EcdsaKeyPair::from_pkcs8(signing, &pkcs8)
            .unwrap()
            .private_key()
            .as_der()
            .unwrap()
            .as_ref()
            .to_vec();
        // dimpl's providers ignore the label, so unusual ones load too.
        for (label, der) in [
            ("PRIVATE KEY", pkcs8.clone()),
            ("EC PRIVATE KEY", sec1.clone()),
            ("UNUSUAL KEY", pkcs8),
            ("CERTIFICATE", sec1),
        ] {
            let pem = pem::encode_config(&pem::Pem::new(label, der.clone()), lf);
            let mut bad_base64 = pem.clone().into_bytes();
            bad_base64[label.len() + 20] = b'!';
            let trailing = format!("{pem}garbage\n");
            let leading = format!("text\n{pem}");
            let unterminated = format!("text {pem}");
            let crlf = format!("{}\r\n", pem.trim_end());
            let blank_line = format!("{pem}\n");
            let space = format!("{pem} ");
            let nul = format!("\0\n{pem}");
            let second_footer = format!("{pem}-----END {label}-----\n");
            for (key, loads, what) in [
                (&der[..], true, "DER"),
                (pem.as_bytes(), true, "PEM"),
                (&pem.as_bytes()[..pem.len() - 30], false, "truncated PEM"),
                (&bad_base64[..], false, "invalid base64"),
                (trailing.as_bytes(), false, "trailing garbage"),
                (leading.as_bytes(), true, "leading text"),
                (
                    unterminated.as_bytes(),
                    false,
                    "preamble without a line feed",
                ),
                (crlf.as_bytes(), true, "CRLF ending"),
                (blank_line.as_bytes(), false, "trailing blank line"),
                (space.as_bytes(), false, "trailing space"),
                (nul.as_bytes(), false, "NUL in the preamble"),
                (second_footer.as_bytes(), false, "second footer"),
                (&der[..der.len() - 1], false, "truncated DER"),
            ] {
                let rind = rind().key_provider.load_private_key(key).is_ok();
                let aws_lc = reference.key_provider.load_private_key(key).is_ok();
                assert_eq!((rind, aws_lc), (loads, loads), "{label} {what}");
            }
            for bad in ["PRIVATE  KEY", " KEY", "KEY \t", "A-B", "K\x01EY"] {
                let key = pem::encode_config(&pem::Pem::new(bad, der.clone()), lf);
                let rind = rind().key_provider.load_private_key(key.as_bytes()).is_ok();
                let aws_lc = reference
                    .key_provider
                    .load_private_key(key.as_bytes())
                    .is_ok();
                assert_eq!((rind, aws_lc), (false, false), "label {bad:?}");
            }
        }
    }
}
