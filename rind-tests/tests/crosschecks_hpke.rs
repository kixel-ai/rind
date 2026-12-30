//! Differential tests of HPKE against an independent implementation, which
//! Miri cannot run.
#![cfg(not(any(miri, target_family = "wasm")))]

#[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
#[path = "oracle/reference.rs"]
mod reference;

/// The NIST curves' independent oracles.
#[allow(dead_code, reason = "HPKE takes only P-521's key agreement from it")]
mod oracle {
    #[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
    use crate::reference;

    mod nist;
    pub(crate) use nist::*;
}

/// HPKE against hpke-rs, as aws-lc-rs exposes none: rind-rustls's tests
/// compare its twelve suites with rustls's over aws-lc's primitives.
mod hpke {
    use hpke_rs::hpke_types::{AeadAlgorithm, KdfAlgorithm, KemAlgorithm};
    use hpke_rs::libcrux::HpkeLibcrux;
    use hpke_rs::rustcrypto::HpkeRustCrypto;
    use hpke_rs::{Hpke, HpkePrivateKey, HpkePublicKey, Mode};
    use hpke_rs_crypto::{HpkeCrypto, HpkeDefaultPrng};
    use proptest::collection::vec;
    use proptest::prelude::*;
    use rind::hpke::*;

    // hpke-rs's RustCrypto backend has no P-521, which `p521_matches_rfc9180`
    // covers, and no post-quantum KEM, which its libcrux backend runs as
    // draft-ietf-hpke-pq-05 does.
    const DH_KEMS: [(&Kem, KemAlgorithm); 3] = [
        (&DHKEM_X25519_HKDF_SHA256, KemAlgorithm::DhKem25519),
        (&DHKEM_P256_HKDF_SHA256, KemAlgorithm::DhKemP256),
        (&DHKEM_P384_HKDF_SHA384, KemAlgorithm::DhKemP384),
    ];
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
    // `None` is export-only.
    const AEADS: [(Option<&Aead>, AeadAlgorithm); 4] = [
        (Some(&AES_128_GCM), AeadAlgorithm::Aes128Gcm),
        (Some(&AES_256_GCM), AeadAlgorithm::Aes256Gcm),
        (Some(&CHACHA20_POLY1305), AeadAlgorithm::ChaCha20Poly1305),
        (None, AeadAlgorithm::HpkeExport),
    ];

    struct Inputs {
        ikm: Vec<u8>,
        info: Vec<u8>,
        aad: Vec<u8>,
        plaintext: Vec<u8>,
        context: Vec<u8>,
        len: usize,
    }

    fn export(f: impl FnOnce(&mut [u8]) -> Result<(), rind::Error>, len: usize) -> Vec<u8> {
        let mut out = vec![0; len];
        f(&mut out).unwrap();
        out
    }

    /// Both directions of one suite, from the key `DeriveKeyPair` gives,
    /// against hpke-rs over `C`.
    fn check<C: HpkeCrypto + HpkeDefaultPrng + 'static>(
        (kem, their_kem): (&'static Kem, KemAlgorithm),
        (kdf, their_kdf): (&'static Kdf, KdfAlgorithm),
        (aead, their_aead): (Option<&'static Aead>, AeadAlgorithm),
        inputs: &Inputs,
    ) -> Result<(), TestCaseError> {
        let Inputs {
            ikm,
            info,
            aad,
            plaintext,
            context,
            len,
        } = inputs;
        let len = *len;
        let mut theirs = Hpke::<C>::new(Mode::Base, their_kem, their_kdf, their_aead);

        // `DeriveKeyPair` gives the same key, which each side loads.
        let private_key = PrivateKey::derive(kem, ikm).unwrap();
        let public_key = private_key.public_key();
        let (their_private, their_public) = theirs.derive_key_pair(ikm).unwrap().into_keys();
        prop_assert_eq!(public_key.as_ref(), their_public.as_slice());
        let loaded = PrivateKey::from_bytes(kem, their_private.as_slice()).unwrap();
        let loaded = loaded.public_key();
        prop_assert_eq!(loaded.as_ref(), public_key.as_ref());
        let their_private = HpkePrivateKey::new(private_key.to_bytes().as_ref().to_vec());
        let their_public = HpkePublicKey::new(public_key.as_ref().to_vec());

        // Their sender to our recipient.
        let (enc, mut their_sender) = theirs
            .setup_sender(&their_public, info, None, None, None)
            .unwrap();
        let their_export = their_sender.export(context, len).unwrap();
        let enc = EncapsulatedKey::from_bytes(kem, &enc).unwrap();
        match aead {
            Some(aead) => {
                let suite = Suite { kdf, aead };
                let ct = their_sender.seal(aad, plaintext).unwrap();
                let mut recipient = Recipient::new(suite, &private_key, &enc, info).unwrap();
                let mut in_out = ct.clone();
                prop_assert_eq!(
                    &*recipient.open_in_place(aad, &mut in_out).unwrap(),
                    &plaintext[..]
                );
                prop_assert_eq!(
                    export(|out| recipient.export(context, out), len),
                    their_export
                );
            }
            None => {
                let recipient = Exporter::recipient(kdf, &private_key, &enc, info).unwrap();
                prop_assert_eq!(
                    export(|out| recipient.export(context, out), len),
                    their_export
                );
            }
        }

        // Our sender to their recipient.
        let (enc, our_export, ct) = match aead {
            Some(aead) => {
                let (enc, mut sender) = Sender::new(Suite { kdf, aead }, public_key, info).unwrap();
                let mut ct = plaintext.clone();
                sender.seal_in_place_append_tag(aad, &mut ct).unwrap();
                (
                    enc,
                    export(|out| sender.export(context, out), len),
                    Some(ct),
                )
            }
            None => {
                let (enc, sender) = Exporter::sender(kdf, public_key, info).unwrap();
                (enc, export(|out| sender.export(context, out), len), None)
            }
        };
        let mut their_recipient = theirs
            .setup_receiver(enc.as_ref(), &their_private, info, None, None, None)
            .unwrap();
        prop_assert_eq!(their_recipient.export(context, len).unwrap(), our_export);
        if let Some(ct) = ct {
            prop_assert_eq!(&their_recipient.open(aad, &ct).unwrap(), plaintext);
        }
        Ok(())
    }

    /// RFC 9180 section 4's labeled HKDF with SHA-512, over RustCrypto's.
    fn labeled_extract(suite: &[u8], salt: &[u8], label: &[u8], ikm: &[u8]) -> Vec<u8> {
        let ikm = [b"HPKE-v1", suite, label, ikm].concat();
        hkdf::Hkdf::<sha2::Sha512>::extract(Some(salt), &ikm)
            .0
            .to_vec()
    }

    fn labeled_expand(suite: &[u8], prk: &[u8], label: &[u8], info: &[u8], len: usize) -> Vec<u8> {
        let len_bytes = u16::try_from(len).unwrap().to_be_bytes();
        let info = [&len_bytes, &b"HPKE-v1"[..], suite, label, info].concat();
        let mut out = vec![0; len];
        hkdf::Hkdf::<sha2::Sha512>::from_prk(prk)
            .unwrap()
            .expand(&info, &mut out)
            .unwrap();
        out
    }

    const P521_KEM: &[u8] = b"KEM\x00\x12";

    /// Section 7.1.3's `DeriveKeyPair`: the scalar of the first candidate, as
    /// a second is needed about once in 2^260 keys.
    fn p521_derive(ikm: &[u8]) -> Vec<u8> {
        let prk = labeled_extract(P521_KEM, b"", b"dkp_prk", ikm);
        let mut scalar = labeled_expand(P521_KEM, &prk, b"candidate", &[0], 66);
        scalar[0] &= 1;
        scalar
    }

    /// What either side exports, from the Diffie-Hellman secret: section
    /// 4.1's `ExtractAndExpand`, then section 5's key schedule in base mode,
    /// with HKDF-SHA512 and no AEAD.
    fn p521_export(
        dh: &[u8],
        enc: &[u8],
        public: &[u8],
        info: &[u8],
        context: &[u8],
        len: usize,
    ) -> Vec<u8> {
        let prk = labeled_extract(P521_KEM, b"", b"eae_prk", dh);
        let kem_context = [enc, public].concat();
        let shared = labeled_expand(P521_KEM, &prk, b"shared_secret", &kem_context, 64);

        let suite = b"HPKE\x00\x12\x00\x03\xff\xff";
        let psk_id_hash = labeled_extract(suite, b"", b"psk_id_hash", b"");
        let info_hash = labeled_extract(suite, b"", b"info_hash", info);
        let schedule = [&[0][..], &psk_id_hash, &info_hash].concat();
        let secret = labeled_extract(suite, &shared, b"secret", b"");
        let exporter = labeled_expand(suite, &secret, b"exp", &schedule, 64);
        labeled_expand(suite, &exporter, b"sec", context, len)
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(32))]

        /// DHKEM(P-521) both ways against RFC 9180 written out over the
        /// curve's independent oracle and RustCrypto's HKDF.
        #[test]
        fn p521_matches_rfc9180(
            ikm in vec(any::<u8>(), 0..80),
            ephemeral_ikm in vec(any::<u8>(), 0..80),
            info in vec(any::<u8>(), 0..64),
            context in vec(any::<u8>(), 0..64),
            len in 0..300usize,
        ) {
            use crate::oracle::Nist;
            let oracle = crate::oracle::p521();
            let kem = &DHKEM_P521_HKDF_SHA512;

            let scalar = p521_derive(&ikm);
            let public = oracle.public_key(&scalar);
            let private_key = PrivateKey::derive(kem, &ikm).unwrap();
            let private_bytes = private_key.to_bytes();
            prop_assert_eq!(private_bytes.as_ref(), &scalar[..]);
            prop_assert_eq!(private_key.public_key().as_ref(), &public[..]);

            // Their sender to our recipient.
            let ephemeral = p521_derive(&ephemeral_ikm);
            let enc = oracle.public_key(&ephemeral);
            let dh = oracle.agree(&ephemeral, &public).unwrap();
            let theirs = p521_export(&dh, &enc, &public, &info, &context, len);
            let enc = EncapsulatedKey::from_bytes(kem, &enc).unwrap();
            let recipient = Exporter::recipient(&HKDF_SHA512, &private_key, &enc, &info).unwrap();
            prop_assert_eq!(export(|out| recipient.export(&context, out), len), theirs);

            // Our sender to their recipient.
            let (enc, sender) = Exporter::sender(&HKDF_SHA512, private_key.public_key(), &info).unwrap();
            let dh = oracle.agree(&scalar, enc.as_ref()).unwrap();
            let theirs = p521_export(&dh, enc.as_ref(), &public, &info, &context, len);
            prop_assert_eq!(export(|out| sender.export(&context, out), len), theirs);
        }
    }

    proptest! {
        #[test]
        fn matches_hpke_rs(
            kem in 0..DH_KEMS.len() + PQ_KEMS.len(),
            kdf in 0..KDFS.len(),
            aead in 0..AEADS.len(),
            ikm in vec(any::<u8>(), 0..80),
            info in vec(any::<u8>(), 0..64),
            aad in vec(any::<u8>(), 0..64),
            plaintext in vec(any::<u8>(), 0..300),
            context in vec(any::<u8>(), 0..64),
            len in 0..300usize,
        ) {
            let inputs = Inputs { ikm, info, aad, plaintext, context, len };
            match kem.checked_sub(DH_KEMS.len()) {
                None => check::<HpkeRustCrypto>(DH_KEMS[kem], KDFS[kdf], AEADS[aead], &inputs)?,
                Some(pq) => check::<HpkeLibcrux>(PQ_KEMS[pq], KDFS[kdf], AEADS[aead], &inputs)?,
            }
        }
    }
}
