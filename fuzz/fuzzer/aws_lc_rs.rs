#![no_main]

//! rind-aws-lc-rs against aws-lc-rs, where rind-aws-lc-rs does more than call
//! rind: loading keys, and the reasons it gives for refusing one; signatures
//! under RSA keys restricted to PSS; the DER reader; TLS record keys and the
//! nonces they refuse; counter nonce sequences; and ciphers whose counter
//! wraps. rind may refuse a key aws-lc-rs loads only as its README says.

use aws_lc_rs as theirs;
use libfuzzer_sys::{arbitrary, arbitrary::Arbitrary, fuzz_target};
use rind_aws_lc_rs as ours;

use edit::edited;

mod der;
mod edit;
mod fixtures;
mod io_der;
mod oracle;

#[derive(Arbitrary, Debug)]
enum Input {
    Der(Vec<u8>),
    /// The loader `loader` indexes, among [`LOADERS`].
    Load {
        loader: u8,
        key: fixtures::Material,
    },
    /// A curve's key from a scalar and a point: the scalar's own, edited.
    Scalar {
        curve: u8,
        scalar: Vec<u8>,
        point: edit::Edit,
    },
    Pss(Pss),
    Tls(Tls),
    Nonces {
        wide: bool,
        identifier: [u8; 8],
        counter: u64,
        limit: u64,
        advances: u8,
    },
    Cipher(Cipher),
}

fuzz_target!(init: loaders_load(), |input: Input| {
    match input {
        Input::Der(input) => {
            let ours = io_der::read_der!(ours, untrusted_07, &input);
            assert_eq!(ours, io_der::read_der!(theirs, untrusted_07, &input));
        }
        Input::Load { loader, key } => {
            let key = key.bytes();
            let loader = loader % LOADERS;
            check(
                loader,
                &key,
                load_ours(loader, &key),
                load_theirs(loader, &key),
            );
        }
        Input::Scalar {
            curve,
            scalar,
            point,
        } => check_scalar(curve % 3, &scalar, &point),
        Input::Pss(input) => pss(&input),
        Input::Tls(input) => tls(&input),
        Input::Nonces {
            wide,
            identifier,
            counter,
            limit,
            advances,
        } => {
            macro_rules! nonces {
                ($c:ident, $builder:ident, $int:ty) => {{
                    use $c::aead::NonceSequence;
                    let mut sequence = $c::aead::nonce_sequence::$builder::new()
                        .identifier(*identifier.first_chunk().unwrap())
                        .counter(counter as $int)
                        .limit(limit as $int)
                        .build();
                    let given: Vec<_> = (0..advances % 16)
                        .map(|_| {
                            let nonce = sequence.advance().ok();
                            (
                                nonce.map(|nonce| nonce.as_ref().to_vec()),
                                sequence.counter(),
                                sequence.generated(),
                            )
                        })
                        .collect();
                    (given, sequence.identifier(), sequence.limit())
                }};
            }
            if wide {
                assert_eq!(
                    nonces!(ours, Counter64Builder, u64),
                    nonces!(theirs, Counter64Builder, u64)
                );
            } else {
                assert_eq!(
                    nonces!(ours, Counter32Builder, u32),
                    nonces!(theirs, Counter32Builder, u32)
                );
            }
        }
        Input::Cipher(input) => cipher(&input),
    }
});

/// What loading a key gives: its public key, or its own bytes where a call
/// gives none, or `KeyRejected`'s name for why it was refused.
type Loaded = Result<Vec<u8>, &'static str>;

/// How many loaders [`loaders`] matches.
const LOADERS: u8 = 33;

macro_rules! loaders {
    ($name:ident, $c:ident) => {
        fn $name(loader: u8, key: &[u8]) -> Loaded {
            use $c::agreement::{self, PrivateKey};
            use $c::rsa::{self, PrivateDecryptingKey, PublicEncryptingKey};
            use $c::signature::{self as sig, EcdsaKeyPair, Ed25519KeyPair, KeyPair, PqdsaKeyPair};

            let refused = |e: $c::error::KeyRejected| e.description_();
            let rsa = |pair: rsa::KeyPair| pair.public_key().as_ref().to_vec();
            let ed25519 = |pair: Ed25519KeyPair| pair.public_key().as_ref().to_vec();
            let ecdsa = |pair: EcdsaKeyPair| pair.public_key().as_ref().to_vec();
            let pqdsa = |pair: PqdsaKeyPair| pair.public_key().as_ref().to_vec();
            let agrees = |key: PrivateKey| key.compute_public_key().unwrap().as_ref().to_vec();
            let index = usize::from(loader);
            let curves = [
                &sig::ECDSA_P256_SHA256_ASN1_SIGNING,
                &sig::ECDSA_P384_SHA384_ASN1_SIGNING,
                &sig::ECDSA_P521_SHA512_ASN1_SIGNING,
            ];
            let sets = [
                &sig::ML_DSA_44_SIGNING,
                &sig::ML_DSA_65_SIGNING,
                &sig::ML_DSA_87_SIGNING,
            ];
            let agreements = [
                &agreement::X25519,
                &agreement::ECDH_P256,
                &agreement::ECDH_P384,
                &agreement::ECDH_P521,
            ];
            let verifies: [&'static dyn sig::VerificationAlgorithm; 8] = [
                &sig::RSA_PKCS1_2048_8192_SHA256,
                &sig::ECDSA_P256_SHA256_ASN1,
                &sig::ECDSA_P384_SHA384_ASN1,
                &sig::ECDSA_P521_SHA512_ASN1,
                &sig::ED25519,
                &sig::ML_DSA_44,
                &sig::ML_DSA_65,
                &sig::ML_DSA_87,
            ];
            match loader {
                0 => rsa::KeyPair::from_pkcs8(key).map(rsa),
                1 => rsa::KeyPair::from_der(key).map(rsa),
                2 => PrivateDecryptingKey::from_pkcs8(key)
                    .map(|key| key.key_size_bytes().to_be_bytes().to_vec()),
                3 => rsa::PublicKey::from_der(key).map(|key| key.as_ref().to_vec()),
                4 => PublicEncryptingKey::from_der(key)
                    .map(|key| key.key_size_bytes().to_be_bytes().to_vec()),
                5 => Ed25519KeyPair::from_pkcs8(key).map(ed25519),
                6 => Ed25519KeyPair::from_pkcs8_maybe_unchecked(key).map(ed25519),
                7 => Ed25519KeyPair::from_seed_unchecked(key).map(ed25519),
                8..=10 => EcdsaKeyPair::from_pkcs8(curves[index - 8], key).map(ecdsa),
                11..=13 => EcdsaKeyPair::from_private_key_der(curves[index - 11], key).map(ecdsa),
                14..=16 => PqdsaKeyPair::from_pkcs8(sets[index - 14], key).map(pqdsa),
                17..=20 => {
                    PrivateKey::from_private_key_der(agreements[index - 17], key).map(agrees)
                }
                21..=24 => {
                    let key = agreement::UnparsedPublicKey::new(agreements[index - 21], key);
                    agreement::ParsedPublicKey::try_from(key).map(|key| key.as_ref().to_vec())
                }
                _ => sig::ParsedPublicKey::new(verifies[index - 25], key)
                    .map(|key| key.as_ref().to_vec()),
            }
            .map_err(refused)
        }
    };
}
loaders!(load_ours, ours);
loaders!(load_theirs, theirs);

/// Checks that every loader takes some fixture, or a mutation would only ever
/// see it refuse. aws-lc-rs loads no X25519 private key from DER.
fn loaders_load() {
    use theirs::signature::KeyPair;

    const X25519_PRIVATE: u8 = 17;
    for loader in (0..LOADERS).filter(|&loader| loader != X25519_PRIVATE) {
        let loads = |key: &Vec<u8>| load_ours(loader, key).is_ok();
        assert!(
            fixtures::KEYS.iter().any(loads),
            "no fixture loads with loader {loader}"
        );
    }
    // A modulus of 11, which aws-lc-rs loads and rind refuses by design.
    let tiny = [0x30, 6, 2, 1, 11, 2, 1, 3];
    for loader in [3, RSA_PUBLIC] {
        check(
            loader,
            &tiny,
            load_ours(loader, &tiny),
            load_theirs(loader, &tiny),
        );
    }
    // X.509's `id-ea-rsa` with the key size it asks for, which aws-lc ignores
    // and rind refuses by design.
    let pair = theirs::rsa::KeyPair::from_pkcs8(include_bytes!(
        "../../rind/src/high/rsa/rsa2048.pkcs8.der"
    ));
    let bits = [&[0], pair.unwrap().public_key().as_ref()].concat();
    let algorithm = [0x30, 10, 6, 4, 0x55, 8, 1, 1, 2, 2, 8, 0];
    let sized = [&algorithm[..], &der::encode(0x03, &bits)].concat();
    let sized = der::encode(0x30, &sized);
    for loader in [3, 4, RSA_PUBLIC] {
        let theirs = load_theirs(loader, &sized);
        assert!(theirs.is_ok());
        check(loader, &sized, load_ours(loader, &sized), theirs);
    }
    // DSA and DH keys, which aws-lc-rs reads before it refuses their
    // algorithm, and rind does not. DSA's q has to be of 160 bits, though
    // neither it nor p need be prime.
    const DSA: &[u8] = &[6, 7, 0x2a, 0x86, 0x48, 0xce, 0x38, 4, 1];
    const DH: &[u8] = &[6, 9, 0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 1, 3, 1];
    let two = [2, 1, 2];
    let integer = |len| der::encode(0x02, &vec![0x7f; len]);
    let q = der::encode(0x02, &[&[0][..], &[0xff; 20]].concat());
    let dsa = der::encode(0x30, &[&integer(21), &q, &two[..]].concat());
    let dsa = der::encode(0x30, &[DSA, &dsa].concat());
    let dh = der::encode(0x30, &[&integer(21), &two[..]].concat());
    let dh = der::encode(0x30, &[DH, &dh].concat());
    let bits = der::encode(0x03, &[&[0], &two[..]].concat());
    let private = [&[2, 1, 0], &dsa[..], &der::encode(0x04, &two)].concat();
    for (loader, key) in [
        (ED25519_PUBLIC, [&dsa[..], &bits].concat()),
        (ED25519_PUBLIC, [&dh[..], &bits].concat()),
        (ED25519_PRIVATE, private),
    ] {
        let key = der::encode(0x30, &key);
        let (ours, theirs) = (load_ours(loader, &key), load_theirs(loader, &key));
        assert_eq!(theirs, Err("WrongAlgorithm"));
        assert_eq!(ours, Err("InvalidEncoding"));
        check(loader, &key, ours, theirs);
    }
}

/// Checks what loader `loader` made of `key` on each side: the same public
/// key, or the same reason to refuse it.
fn check(loader: u8, key: &[u8], ours: Loaded, theirs: Loaded) {
    match (&ours, &theirs) {
        (Ok(_), Ok(_)) => assert_eq!(ours, theirs, "loader {loader}"),
        (Ok(_), Err(why)) => panic!("loader {loader} takes a key that is {why}"),
        (Err(why), Ok(_)) => assert!(
            by_design(loader, key),
            "loader {loader} refuses a sound key as {why}"
        ),
        // A malformed key may be named for its algorithm or size instead, and
        // a DSA or DH key for its encoding.
        (Err(ours), Err(theirs)) => assert!(
            ours == theirs
                || matches!(*ours, "WrongAlgorithm" | "TooSmall" | "TooLarge")
                    && matches!(
                        *theirs,
                        "InvalidEncoding" | "UnexpectedError" | "InconsistentComponents"
                    )
                || (*ours, *theirs) == ("InvalidEncoding", "WrongAlgorithm") && der::dsa_or_dh(key),
            "loader {loader}: rind says {ours}, aws-lc-rs {theirs}"
        ),
    }
}

/// Whether loader `loader` refuses `key` by design where aws-lc-rs loads it: for
/// the bytes after its DER, how a private key gives its curve, an RSA public
/// key's algorithm parameters or size, or an Ed25519 public key that is no point. An
/// ECDSA or agreement public key has no such difference, nor a raw seed.
fn by_design(loader: u8, key: &[u8]) -> bool {
    match loader {
        0..=2 | 5 | 6 | 8..=20 => der::refused_private(key),
        // An RSA public key is DER in both its forms.
        3 | 4 | RSA_PUBLIC => {
            der::trailing(key)
                || der::rsa_spki_parameters(key)
                || loader != 4 && modulus_out_of_range(key)
        }
        ED25519_PUBLIC => der::trailing_spki(key) || no_ed25519_key(key),
        30..=32 => der::trailing_spki(key),
        _ => false,
    }
}

/// The loader of RSA public keys to verify with.
const RSA_PUBLIC: u8 = 25;

/// Whether aws-lc-rs loads the RSA public key `key` with a modulus outside
/// rind's range, 1017 to 8192 bits.
fn modulus_out_of_range(key: &[u8]) -> bool {
    theirs::rsa::PublicKey::from_der(key).is_ok_and(|key| {
        let modulus = key.modulus();
        let modulus = modulus.big_endian_without_leading_zero();
        let zeros = modulus.first().map_or(8, |b| b.leading_zeros() as usize);
        !(1017..=8192).contains(&(modulus.len() * 8 - zeros))
    })
}

/// The loader of Ed25519 key pairs from PKCS#8.
const ED25519_PRIVATE: u8 = 5;

/// The loader of Ed25519 public keys.
const ED25519_PUBLIC: u8 = 29;

/// Whether the 32 bytes that end `key` are no point, or one of small order,
/// under which nothing verifies.
fn no_ed25519_key(key: &[u8]) -> bool {
    key.last_chunk()
        .is_some_and(|key| !oracle::ed25519_point(key) || oracle::ed25519_small_order(key))
}

fn check_scalar(curve: u8, scalar: &[u8], edit: &edit::Edit) {
    let index = usize::from(curve);
    let (agreement, len) = [
        (&theirs::agreement::ECDH_P256, 32),
        (&theirs::agreement::ECDH_P384, 48),
        (&theirs::agreement::ECDH_P521, 66),
    ][index];
    // The scalar at the curve's width, whatever zeros it came with or without.
    let digits = &scalar[scalar.iter().take_while(|&&byte| byte == 0).count()..];
    let mut full = vec![0; len.max(digits.len())];
    let start = full.len() - digits.len();
    full[start..].copy_from_slice(digits);
    let point = theirs::agreement::PrivateKey::from_private_key(agreement, &full)
        .and_then(|key| Ok(key.compute_public_key()?.as_ref().to_vec()));
    let point = edited(&point.unwrap_or_else(|_| vec![4; 1 + 2 * len]), edit);
    macro_rules! load {
        ($c:ident) => {{
            use $c::signature::*;
            let curves = [
                &ECDSA_P256_SHA256_ASN1_SIGNING,
                &ECDSA_P384_SHA384_ASN1_SIGNING,
                &ECDSA_P521_SHA512_ASN1_SIGNING,
            ];
            EcdsaKeyPair::from_private_key_and_public_key(curves[index], scalar, &point)
                .map(|pair| pair.public_key().as_ref().to_vec())
                .map_err(|e| e.description_())
        }};
    }
    assert_eq!(load!(ours), load!(theirs));
}

/// A signature by the test key, under a `SubjectPublicKeyInfo` that names
/// it for RSA or for PSS alone, with any parameters.
#[derive(Arbitrary, Debug)]
struct Pss {
    signs: u8,
    verifies: u8,
    message: Vec<u8>,
    signature: edit::Edit,
    parameters: Option<Parameters>,
    key: edit::Edit,
}

/// RFC 4055's `RSASSA-PSS-params`, each field left out if `None`.
#[derive(Arbitrary, Debug)]
struct Parameters {
    hash: Option<Hash>,
    mask: Option<Hash>,
    salt_len: Option<u8>,
    trailer: Option<u8>,
    edit: edit::Edit,
}

#[derive(Arbitrary, Debug)]
enum Hash {
    Sha1,
    Sha256,
    Sha384,
    Sha512,
}

impl Hash {
    /// The hash's `AlgorithmIdentifier`.
    fn identifier(&self) -> Vec<u8> {
        let oid: &[u8] = match self {
            Self::Sha1 => &[0x2b, 0x0e, 0x03, 0x02, 0x1a],
            Self::Sha256 => &[0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01],
            Self::Sha384 => &[0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x02],
            Self::Sha512 => &[0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x03],
        };
        der::encode(0x30, &[der::encode(0x06, oid), vec![5, 0]].concat())
    }
}

impl Parameters {
    fn encode(&self) -> Vec<u8> {
        const MGF1: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x08];
        let integer = |value: u8| {
            let pad = (value & 0x80 != 0).then_some(0);
            der::encode(0x02, &pad.into_iter().chain([value]).collect::<Vec<_>>())
        };
        let mask = self
            .mask
            .as_ref()
            .map(|hash| der::encode(0x30, &[der::encode(0x06, MGF1), hash.identifier()].concat()));
        let fields = [
            self.hash.as_ref().map(Hash::identifier),
            mask,
            self.salt_len.map(integer),
            self.trailer.map(integer),
        ];
        let fields = fields
            .into_iter()
            .zip(0xa0..)
            .filter_map(|(field, tag)| field.map(|field| der::encode(tag, &field)));
        edited(
            &der::encode(0x30, &fields.collect::<Vec<_>>().concat()),
            &self.edit,
        )
    }
}

fn pss(input: &Pss) {
    use theirs::signature::{KeyPair as _, RsaKeyPair};
    const RSA: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01];
    const RSASSA_PSS: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0a];
    static KEY: std::sync::LazyLock<RsaKeyPair> = std::sync::LazyLock::new(|| {
        RsaKeyPair::from_pkcs8(include_bytes!("../../rind/src/high/rsa/rsa2048.pkcs8.der")).unwrap()
    });

    let encodings: [&'static theirs::signature::RsaSignatureEncoding; 4] = [
        &theirs::signature::RSA_PSS_SHA256,
        &theirs::signature::RSA_PSS_SHA384,
        &theirs::signature::RSA_PSS_SHA512,
        &theirs::signature::RSA_PKCS1_SHA256,
    ];
    let mut signature = vec![0; KEY.public_modulus_len()];
    KEY.sign(
        encodings[usize::from(input.signs) % encodings.len()],
        &theirs::rand::SystemRandom::new(),
        &input.message,
        &mut signature,
    )
    .unwrap();
    input.signature.apply(&mut signature);

    let identifier = match &input.parameters {
        Some(parameters) => [der::encode(0x06, RSASSA_PSS), parameters.encode()].concat(),
        None if input.verifies & 0x80 != 0 => der::encode(0x06, RSASSA_PSS),
        None => [der::encode(0x06, RSA), vec![5, 0]].concat(),
    };
    let bits = [&[0], KEY.public_key().as_ref()].concat();
    let key = [der::encode(0x30, &identifier), der::encode(0x03, &bits)].concat();
    let key = edited(&der::encode(0x30, &key), &input.key);

    /// Whether the key loads, and the signature verifies under it.
    macro_rules! verify {
        ($c:ident) => {{
            use $c::signature::*;
            let algorithms: [&'static RsaParameters; 7] = [
                &RSA_PSS_2048_8192_SHA256,
                &RSA_PSS_2048_8192_SHA384,
                &RSA_PSS_2048_8192_SHA512,
                &RSA_PKCS1_2048_8192_SHA256,
                &RSA_PKCS1_2048_8192_SHA384,
                &RSA_PKCS1_2048_8192_SHA512,
                &RSA_PKCS1_3072_8192_SHA384,
            ];
            let algorithm = algorithms[usize::from(input.verifies & 0x7f) % algorithms.len()];
            let verified = UnparsedPublicKey::new(algorithm, &key)
                .verify(&input.message, &signature)
                .is_ok();
            let parsed = ParsedPublicKey::new(algorithm, &key)
                .map(|key| key.verify_sig(&input.message, &signature).is_ok())
                .map_err(|e| e.description_());
            assert_eq!(verified, parsed == Ok(true));
            parsed
        }};
    }
    let (ours, theirs) = (verify!(ours), verify!(theirs));
    if let (Ok(ours), Ok(theirs)) = (ours, theirs) {
        return assert_eq!(ours, theirs);
    }
    // The loader of the same algorithms' keys.
    check(
        25,
        &key,
        ours.map(|_| Vec::new()),
        theirs.map(|_| Vec::new()),
    );
}

#[derive(Arbitrary, Debug)]
struct Tls {
    aes_256: bool,
    tls13: bool,
    key: [u8; 32],
    iv: [u8; 12],
    /// The first record's sequence number.
    first: u64,
    records: Vec<Record>,
}

#[derive(Arbitrary, Debug)]
struct Record {
    /// Added to the last sequence number, or subtracted if negative.
    step: i8,
    /// What the fixed part of the nonce differs by.
    fixed: u8,
    append: bool,
    aad: Vec<u8>,
    plaintext: Vec<u8>,
    edit: edit::Edit,
}

/// The most records sealed under one key.
const MAX_RECORDS: usize = 16;

fn tls(input: &Tls) {
    /// Each record's result, its buffer, and what opening it, edited, gives.
    macro_rules! records {
        ($c:ident) => {{
            use $c::aead::*;
            let (algorithm, len) = match input.aes_256 {
                true => (&AES_256_GCM, 32),
                false => (&AES_128_GCM, 16),
            };
            let protocol = match input.tls13 {
                true => TlsProtocolId::TLS13,
                false => TlsProtocolId::TLS12,
            };
            let key = &input.key[..len];
            let mut sealing = TlsRecordSealingKey::new(algorithm, protocol, key).unwrap();
            let opening = TlsRecordOpeningKey::new(algorithm, protocol, key).unwrap();
            let mut sequence = input.first;
            let mut results = Vec::new();
            for record in input.records.iter().take(MAX_RECORDS) {
                sequence = sequence.wrapping_add_signed(record.step.into());
                let mut nonce = input.iv;
                nonce[0] ^= record.fixed;
                match input.tls13 {
                    true => {
                        for (byte, sequence) in nonce[4..].iter_mut().zip(sequence.to_be_bytes()) {
                            *byte ^= sequence;
                        }
                    }
                    false => nonce[4..].copy_from_slice(&sequence.to_be_bytes()),
                }
                let nonce = || Nonce::assume_unique_for_key(nonce);
                let aad = || Aad::from(&record.aad[..]);
                let mut in_out = record.plaintext.clone();
                let sealed = match record.append {
                    true => sealing.seal_in_place_append_tag(nonce(), aad(), &mut in_out),
                    false => sealing
                        .seal_in_place_separate_tag(nonce(), aad(), &mut in_out)
                        .map(|tag| in_out.extend(tag.as_ref())),
                };
                let mut opened = edited(&in_out, &record.edit);
                let plaintext = opening
                    .open_in_place(nonce(), aad(), &mut opened)
                    .map(|plaintext| plaintext.to_vec())
                    .ok();
                results.push((sealed.is_ok(), in_out, plaintext));
            }
            results
        }};
    }
    assert_eq!(records!(ours), records!(theirs));
}

#[derive(Arbitrary, Debug)]
struct Cipher {
    key: [u8; 32],
    algorithm: u8,
    mode: Mode,
    iv: [u8; 16],
    /// How many of the counter's last bytes are 0xff but for its last, which
    /// is `iv`'s, so that it wraps within a message.
    carry: u8,
    input: Vec<u8>,
    edit: edit::Edit,
}

#[derive(Arbitrary, Debug)]
enum Mode {
    Ctr,
    Cbc,
    CbcPkcs7,
}

fn cipher(input: &Cipher) {
    let mut iv = input.iv;
    let carry = usize::from(input.carry) % 16;
    iv[15 - carry..15].fill(0xff);
    iv[15] |= if carry > 0 { 0xf0 } else { 0 };
    /// What encrypting gives, and what decrypting that, edited, does.
    macro_rules! run {
        ($c:ident) => {{
            use $c::cipher::*;
            let (algorithm, len) =
                [(&AES_128, 16), (&AES_192, 24), (&AES_256, 32)][usize::from(input.algorithm) % 3];
            let key = || UnboundCipherKey::new(algorithm, &input.key[..len]).unwrap();
            let mut in_out = input.input.clone();
            let context = EncryptionContext::Iv128(iv.into());
            let encrypted = match input.mode {
                Mode::Ctr => EncryptingKey::ctr(key())
                    .unwrap()
                    .less_safe_encrypt(&mut in_out, context),
                Mode::Cbc => EncryptingKey::cbc(key())
                    .unwrap()
                    .less_safe_encrypt(&mut in_out, context),
                Mode::CbcPkcs7 => PaddedBlockEncryptingKey::cbc_pkcs7(key())
                    .unwrap()
                    .less_safe_encrypt(&mut in_out, context),
            };
            let encrypted = encrypted.map(|_| in_out.clone()).ok();
            let mut in_out = edited(&in_out, &input.edit);
            let context = DecryptionContext::Iv128(iv.into());
            let decrypted = match input.mode {
                Mode::Ctr => DecryptingKey::ctr(key())
                    .unwrap()
                    .decrypt(&mut in_out, context),
                Mode::Cbc => DecryptingKey::cbc(key())
                    .unwrap()
                    .decrypt(&mut in_out, context),
                Mode::CbcPkcs7 => PaddedBlockDecryptingKey::cbc_pkcs7(key())
                    .unwrap()
                    .decrypt(&mut in_out, context),
            };
            (
                encrypted,
                decrypted.map(|plaintext| plaintext.to_vec()).ok(),
            )
        }};
    }
    assert_eq!(run!(ours), run!(theirs));
}
