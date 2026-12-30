//! Differential tests of HPKE against an independent implementation, which
//! Miri cannot run.
#![cfg(not(any(miri, target_family = "wasm")))]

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

    // hpke-rs's RustCrypto backend has no P-521, which RFC 9180's vectors
    // cover, and no post-quantum KEM, which its libcrux backend runs as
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
