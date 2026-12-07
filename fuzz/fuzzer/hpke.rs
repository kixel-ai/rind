#![no_main]

//! HPKE against rustls's aws-lc-rs provider, which builds RFC 9180 from
//! aws-lc's primitives (aws-lc-rs exposes no HPKE of its own), and hpke-rs
//! over RustCrypto, which shares no code with rind: each side opens what the
//! others seal, and a tampered encapsulated key or ciphertext fails on both
//! or opens to the same plaintext on both. hpke-rs's RustCrypto backend has
//! no P-521, and it checks only what rind opens. The post-quantum KEMs, which
//! neither rustls nor RustCrypto's backend has, run against hpke-rs over
//! libcrux alone, in every mode rind has: seal, open, export, and malformed
//! encapsulated keys, public keys, ciphertexts, and AAD.

use hpke_rs::hpke_types::{AeadAlgorithm, KdfAlgorithm, KemAlgorithm};
use hpke_rs::libcrux::HpkeLibcrux;
use hpke_rs::rustcrypto::HpkeRustCrypto;
use hpke_rs::{Hpke, Mode};
use libfuzzer_sys::{arbitrary, arbitrary::Arbitrary, fuzz_target};
use rind::hpke::*;
use rustls::crypto::aws_lc_rs::hpke::ALL_SUPPORTED_SUITES;
use rustls::crypto::hpke::{EncapsulatedSecret, HpkePrivateKey, HpkePublicKey};

mod edit;

/// Ours, in the order of aws-lc-rs's `ALL_SUPPORTED_SUITES`.
const SUITES: [(&Kem, Suite); 12] = [
    suite(&DHKEM_P256_HKDF_SHA256, &HKDF_SHA256, &AES_128_GCM),
    suite(&DHKEM_P256_HKDF_SHA256, &HKDF_SHA256, &AES_256_GCM),
    suite(&DHKEM_P256_HKDF_SHA256, &HKDF_SHA256, &CHACHA20_POLY1305),
    suite(&DHKEM_P384_HKDF_SHA384, &HKDF_SHA384, &AES_128_GCM),
    suite(&DHKEM_P384_HKDF_SHA384, &HKDF_SHA384, &AES_256_GCM),
    suite(&DHKEM_P384_HKDF_SHA384, &HKDF_SHA384, &CHACHA20_POLY1305),
    suite(&DHKEM_P521_HKDF_SHA512, &HKDF_SHA512, &AES_128_GCM),
    suite(&DHKEM_P521_HKDF_SHA512, &HKDF_SHA512, &AES_256_GCM),
    suite(&DHKEM_P521_HKDF_SHA512, &HKDF_SHA512, &CHACHA20_POLY1305),
    suite(&DHKEM_X25519_HKDF_SHA256, &HKDF_SHA256, &AES_128_GCM),
    suite(&DHKEM_X25519_HKDF_SHA256, &HKDF_SHA256, &AES_256_GCM),
    suite(&DHKEM_X25519_HKDF_SHA256, &HKDF_SHA256, &CHACHA20_POLY1305),
];

const fn suite(kem: &'static Kem, kdf: &'static Kdf, aead: &'static Aead) -> (&'static Kem, Suite) {
    (kem, Suite { kdf, aead })
}

/// hpke-rs's suite of `SUITES[index]`, or `None` for P-521's.
fn independent(index: usize) -> Option<Hpke<HpkeRustCrypto>> {
    let (kem, kdf) = match index / 3 {
        0 => (KemAlgorithm::DhKemP256, KdfAlgorithm::HkdfSha256),
        1 => (KemAlgorithm::DhKemP384, KdfAlgorithm::HkdfSha384),
        2 => return None,
        _ => (KemAlgorithm::DhKem25519, KdfAlgorithm::HkdfSha256),
    };
    let aead = [
        AeadAlgorithm::Aes128Gcm,
        AeadAlgorithm::Aes256Gcm,
        AeadAlgorithm::ChaCha20Poly1305,
    ][index % 3];
    Some(Hpke::new(Mode::Base, kem, kdf, aead))
}

/// The post-quantum KEMs and hpke-rs's names for them, which draft-ietf-hpke-pq
/// gives the same codepoints.
const PQ_KEMS: [(&Kem, KemAlgorithm); 4] = [
    (&ML_KEM_512, KemAlgorithm::MlKem512),
    (&ML_KEM_768, KemAlgorithm::MlKem768),
    (&ML_KEM_1024, KemAlgorithm::MlKem1024),
    (&MLKEM768_X25519, KemAlgorithm::XWingDraft06),
];
const KDFS: [(&Kdf, KdfAlgorithm); 3] = [
    (&HKDF_SHA256, KdfAlgorithm::HkdfSha256),
    (&HKDF_SHA384, KdfAlgorithm::HkdfSha384),
    (&HKDF_SHA512, KdfAlgorithm::HkdfSha512),
];
/// `None` is export-only.
const AEADS: [(Option<&Aead>, AeadAlgorithm); 4] = [
    (Some(&AES_128_GCM), AeadAlgorithm::Aes128Gcm),
    (Some(&AES_256_GCM), AeadAlgorithm::Aes256Gcm),
    (Some(&CHACHA20_POLY1305), AeadAlgorithm::ChaCha20Poly1305),
    (None, AeadAlgorithm::HpkeExport),
];

#[derive(Arbitrary, Debug)]
struct Input {
    suite: u8,
    kdf: u8,
    aead: u8,
    context: Vec<u8>,
    len: u16,
    ikm: Vec<u8>,
    info: Vec<u8>,
    aad: Vec<u8>,
    plaintext: Vec<u8>,
    enc: edit::Edit,
    ciphertext: edit::Edit,
    peer: Vec<u8>,
    public_key: edit::Edit,
}

fuzz_target!(|input: Input| {
    let index = usize::from(input.suite) % (SUITES.len() + PQ_KEMS.len());
    if let Some(pq) = index.checked_sub(SUITES.len()) {
        return post_quantum(PQ_KEMS[pq], &input);
    }
    let ((kem, suite), theirs) = (SUITES[index], ALL_SUPPORTED_SUITES[index]);
    let private_key = PrivateKey::derive(kem, &input.ikm).unwrap();
    let public_key = private_key.public_key();
    let their_private = || HpkePrivateKey::from(private_key.to_bytes().as_ref().to_vec());
    let their_public = HpkePublicKey(public_key.as_ref().to_vec());
    let mut independent = independent(index);
    let independent_private =
        hpke_rs::HpkePrivateKey::new(private_key.to_bytes().as_ref().to_vec());
    let independent_public = hpke_rs::HpkePublicKey::new(public_key.as_ref().to_vec());

    // hpke-rs derives the same key, where it takes the IKM.
    if let Some(Ok(pair)) = independent
        .as_ref()
        .map(|hpke| hpke.derive_key_pair(&input.ikm))
    {
        assert_eq!(pair.into_keys().1.as_slice(), public_key.as_ref());
    }

    // Ours opens what theirs seals, tampered with or not, as theirs does.
    let (enc, ciphertext) = theirs
        .seal(&input.info, &input.aad, &input.plaintext, &their_public)
        .unwrap();
    let mut enc = enc.0;
    let mut ciphertext = ciphertext;
    let changed = input.enc.apply(&mut enc) | input.ciphertext.apply(&mut ciphertext);
    let ours = Recipient::new(suite, &private_key, &enc, &input.info).and_then(|mut recipient| {
        let mut in_out = ciphertext.clone();
        recipient
            .open_in_place(&input.aad, &mut in_out)
            .map(|plaintext| plaintext.to_vec())
    });
    if !changed {
        assert_eq!(ours.as_deref(), Ok(&input.plaintext[..]));
    }
    // Both take or refuse `enc` alike, compressed and hybrid points included.
    let enc = EncapsulatedSecret(enc);
    assert_eq!(
        Recipient::new(suite, &private_key, &enc.0, &input.info).is_ok(),
        theirs
            .setup_opener(&enc, &input.info, &their_private())
            .is_ok(),
    );
    let theirs_opened = theirs.open(&enc, &input.info, &input.aad, &ciphertext, &their_private());
    if let (Ok(ours), Some(hpke)) = (&ours, &mut independent) {
        let opened = hpke
            .setup_receiver(&enc.0, &independent_private, &input.info, None, None, None)
            .and_then(|mut receiver| receiver.open(&input.aad, &ciphertext));
        assert_eq!(opened.as_ref(), Ok(ours));
    }
    assert_eq!(ours.ok(), theirs_opened.ok());

    // Theirs opens what ours seals.
    let (enc, mut sender) = Sender::new(suite, public_key, &input.info).unwrap();
    let mut sealed = input.plaintext.clone();
    sender
        .seal_in_place_append_tag(&input.aad, &mut sealed)
        .unwrap();
    let enc = EncapsulatedSecret(enc.as_ref().to_vec());
    let opened = theirs.open(&enc, &input.info, &input.aad, &sealed, &their_private());
    assert_eq!(opened.unwrap(), input.plaintext);

    // Each of rind and hpke-rs opens what the other seals.
    if let Some(hpke) = &mut independent {
        let mut receiver = hpke
            .setup_receiver(&enc.0, &independent_private, &input.info, None, None, None)
            .unwrap();
        assert_eq!(receiver.open(&input.aad, &sealed).unwrap(), input.plaintext);

        let (enc, mut sender) = hpke
            .setup_sender(&independent_public, &input.info, None, None, None)
            .unwrap();
        let mut sealed = sender.seal(&input.aad, &input.plaintext).unwrap();
        let mut recipient = Recipient::new(suite, &private_key, &enc, &input.info).unwrap();
        let opened = recipient.open_in_place(&input.aad, &mut sealed).unwrap();
        assert_eq!(opened, &input.plaintext[..]);
    }

    // Both take or refuse a peer's public key alike.
    let ours = PublicKey::new(kem, &input.peer)
        .and_then(|peer| Sender::new(suite, &peer, &input.info))
        .is_ok();
    if input.peer.len() == public_key.as_ref().len() && !hybrid(kem, &input.peer) {
        let theirs = theirs
            .setup_sealer(&input.info, &HpkePublicKey(input.peer))
            .is_ok();
        assert_eq!(ours, theirs);
    } else {
        assert!(!ours);
    }
});

/// Whether `point` is a NIST KEM's point in X9.62's hybrid form, which
/// aws-lc-rs takes as a public key and rind refuses, since RFC 9180 defines
/// only the uncompressed point and the KEM context hashes a key as sent, so
/// that no recipient opens what aws-lc-rs seals to one.
fn hybrid(kem: &Kem, point: &[u8]) -> bool {
    !core::ptr::eq(kem, &DHKEM_X25519_HKDF_SHA256) && matches!(point.first(), Some(6 | 7))
}

/// The post-quantum `kem` against hpke-rs over libcrux, the only HPKE that
/// runs draft-ietf-hpke-pq, in the suite `input` picks. Every input costs a
/// few KEM operations, so a long one only lengthens the hashes and the AEAD.
fn post_quantum((kem, their_kem): (&'static Kem, KemAlgorithm), input: &Input) {
    let (kdf, their_kdf) = KDFS[usize::from(input.kdf) % KDFS.len()];
    let (aead, their_aead) = AEADS[usize::from(input.aead) % AEADS.len()];
    // An export is at most 255 hash lengths; the cost is the hashing.
    let len = usize::from(input.len) % 1024;
    let mut theirs = Hpke::<HpkeLibcrux>::new(Mode::Base, their_kem, their_kdf, their_aead);
    let info = &input.info[..];
    let aad = &input.aad[..];
    let context = &input.context[..];

    // `DeriveKeyPair` gives the same key, whatever the length of the IKM.
    let private_key = PrivateKey::derive(kem, &input.ikm).unwrap();
    let public_key = private_key.public_key();
    let (their_private, their_public) = theirs.derive_key_pair(&input.ikm).unwrap().into_keys();
    assert_eq!(public_key.as_ref(), their_public.as_slice());
    let loaded = PrivateKey::from_bytes(kem, their_private.as_slice()).unwrap();
    assert_eq!(loaded.public_key().as_ref(), public_key.as_ref());
    let their_private = hpke_rs::HpkePrivateKey::new(private_key.to_bytes().as_ref().to_vec());
    let their_public = hpke_rs::HpkePublicKey::new(public_key.as_ref().to_vec());

    let export = |f: &mut dyn FnMut(&mut [u8]) -> Result<(), rind::Error>| {
        let mut out = vec![0; len];
        f(&mut out).map(|()| out)
    };

    // Their sender to our recipient, with `enc` and the ciphertext tampered
    // with or not: both refuse, or both agree on the plaintext and exports.
    let (enc, mut their_sender) = theirs
        .setup_sender(&their_public, info, None, None, None)
        .unwrap();
    let their_export = their_sender.export(context, len).unwrap();
    let sealed = aead.map(|_| their_sender.seal(aad, &input.plaintext).unwrap());
    let mut enc = enc;
    let mut ciphertext = sealed.clone().unwrap_or_default();
    let changed = input.enc.apply(&mut enc) | input.ciphertext.apply(&mut ciphertext);
    // The plaintext and the export, each refused or given, as an implicitly
    // rejected ciphertext gives both sides the same unrelated key.
    let mut ours_setup = true;
    let ours = match aead {
        Some(aead) => match Recipient::new(Suite { kdf, aead }, &private_key, &enc, info) {
            Ok(mut recipient) => {
                let mut in_out = ciphertext.clone();
                let opened = recipient
                    .open_in_place(aad, &mut in_out)
                    .ok()
                    .map(|plaintext| plaintext.to_vec());
                (
                    opened,
                    export(&mut |out| recipient.export(context, out)).ok(),
                )
            }
            Err(_) => {
                ours_setup = false;
                (None, None)
            }
        },
        None => match Exporter::recipient(kdf, &private_key, &enc, info) {
            Ok(recipient) => (None, export(&mut |out| recipient.export(context, out)).ok()),
            Err(_) => {
                ours_setup = false;
                (None, None)
            }
        },
    };
    let mut their_receiver = theirs.setup_receiver(&enc, &their_private, info, None, None, None);
    let theirs_out = match their_receiver.as_mut() {
        Ok(receiver) => (
            aead.and_then(|_| receiver.open(aad, &ciphertext).ok()),
            receiver.export(context, len).ok(),
        ),
        Err(_) => (None, None),
    };
    assert_eq!(
        ours_setup,
        their_receiver.is_ok(),
        "setup disagrees on an enc of {} bytes",
        enc.len()
    );
    if !changed {
        assert_eq!(ours.0.is_some(), aead.is_some());
        assert_eq!(
            ours.0.as_ref().unwrap_or(&input.plaintext),
            &input.plaintext
        );
        assert_eq!(ours.1.as_deref(), Some(&their_export[..]));
    }
    assert_eq!(ours, theirs_out);

    // Theirs opens what ours seals.
    let (enc, our_export, sealed) = match aead {
        Some(aead) => {
            let (enc, mut sender) = Sender::new(Suite { kdf, aead }, public_key, info).unwrap();
            let mut sealed = input.plaintext.clone();
            sender.seal_in_place_append_tag(aad, &mut sealed).unwrap();
            let exported = export(&mut |out| sender.export(context, out)).unwrap();
            (enc, exported, Some(sealed))
        }
        None => {
            let (enc, sender) = Exporter::sender(kdf, public_key, info).unwrap();
            (
                enc,
                export(&mut |out| sender.export(context, out)).unwrap(),
                None,
            )
        }
    };
    let mut receiver = theirs
        .setup_receiver(enc.as_ref(), &their_private, info, None, None, None)
        .unwrap();
    assert_eq!(receiver.export(context, len).unwrap(), our_export);
    if let Some(sealed) = sealed {
        assert_eq!(receiver.open(aad, &sealed).unwrap(), input.plaintext);

        // A tampered AAD or ciphertext fails on both, never panics.
        if !input.aad.is_empty() {
            let mut other = input.aad.clone();
            other[0] ^= 1;
            assert!(receiver.open(&other, &sealed).is_err());
        }
    }

    // Each of rind and hpke-rs opens what the other seals.
    let (enc, mut their_sender) = theirs
        .setup_sender(&their_public, info, None, None, None)
        .unwrap();
    let their_export = their_sender.export(context, len).unwrap();
    match aead {
        Some(aead) => {
            let mut sealed = their_sender.seal(aad, &input.plaintext).unwrap();
            let mut recipient =
                Recipient::new(Suite { kdf, aead }, &private_key, &enc, info).unwrap();
            let opened = recipient.open_in_place(aad, &mut sealed).unwrap();
            assert_eq!(opened, &input.plaintext[..]);
            assert_eq!(
                export(&mut |out| recipient.export(context, out)).unwrap(),
                their_export
            );
        }
        None => {
            let recipient = Exporter::recipient(kdf, &private_key, &enc, info).unwrap();
            assert_eq!(
                export(&mut |out| recipient.export(context, out)).unwrap(),
                their_export
            );
        }
    }

    // Both take or refuse a peer's public key alike, a fuzzer-written one or
    // a valid one tampered with, which reaches the modulus checks.
    let mut edited = public_key.as_ref().to_vec();
    input.public_key.apply(&mut edited);
    for peer in [&input.peer, &edited] {
        let ours = PublicKey::new(kem, peer)
            .and_then(|peer| match aead {
                Some(aead) => Sender::new(Suite { kdf, aead }, &peer, info).map(drop),
                None => Exporter::sender(kdf, &peer, info).map(drop),
            })
            .is_ok();
        let theirs = theirs
            .setup_sender(
                &hpke_rs::HpkePublicKey::new(peer.clone()),
                info,
                None,
                None,
                None,
            )
            .is_ok();
        assert_eq!(ours, theirs, "public key of {} bytes", peer.len());
    }
}
