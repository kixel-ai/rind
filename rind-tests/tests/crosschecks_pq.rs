//! Differential tests of ML-KEM and ML-DSA against aws-lc and
//! independent oracles, which Miri cannot run.
#![cfg(not(any(miri, target_family = "wasm")))]

use rind_test_support::vectors::der;

mod mlkem {
    use aws_lc_rs::kem::{
        Algorithm, AlgorithmId, Ciphertext, DecapsulationKey, ML_KEM_512, ML_KEM_768, ML_KEM_1024,
    };
    use proptest::prelude::*;
    use rind::kem;

    // aws-lc-rs decapsulates what we encapsulate to its key.
    fn encapsulated_by_ours<A: kem::Algorithm>(
        algorithm: &'static Algorithm<AlgorithmId>,
    ) -> Result<(), TestCaseError> {
        let theirs = DecapsulationKey::generate(algorithm).unwrap();
        let theirs_public = theirs.encapsulation_key().unwrap().key_bytes().unwrap();
        let (ciphertext, secret) = kem::EncapsulationKey::<A>::new(theirs_public.as_ref())
            .unwrap()
            .encapsulate()
            .unwrap();
        let theirs_secret = theirs
            .decapsulate(Ciphertext::from(ciphertext.as_ref()))
            .unwrap();
        prop_assert_eq!(secret.as_ref(), theirs_secret.as_ref());
        Ok(())
    }

    // aws-lc-rs decapsulates what we encapsulate from a message we supply, and
    // the same message gives the same ciphertext. aws-lc-rs has no
    // deterministic encapsulation, so its secret is the only reference here;
    // the vectors that fix the ciphertext are FIPS 203's, in rind's own tests.
    fn encapsulated_from_a_message<A: kem::MlKem>(
        algorithm: &'static Algorithm<AlgorithmId>,
        message: [u8; 32],
    ) -> Result<(), TestCaseError> {
        let theirs = DecapsulationKey::generate(algorithm).unwrap();
        let theirs_public = theirs.encapsulation_key().unwrap().key_bytes().unwrap();
        let key = kem::EncapsulationKey::<A>::new(theirs_public.as_ref()).unwrap();
        let take = || kem::Message::from_random_bytes(&mut message.clone());
        let (ciphertext, secret) = take().encapsulate(&key);
        let (again, _) = take().encapsulate(&key);
        prop_assert_eq!(ciphertext.as_ref(), again.as_ref());
        let theirs_secret = theirs
            .decapsulate(Ciphertext::from(ciphertext.as_ref()))
            .unwrap();
        prop_assert_eq!(secret.as_ref(), theirs_secret.as_ref());
        Ok(())
    }

    // Each case generates a key, which is slow under emulation.
    proptest! {
        #![proptest_config(ProptestConfig::with_cases(32))]

        #[test]
        fn encapsulated_from_a_message_512(message in any::<[u8; 32]>()) {
            encapsulated_from_a_message::<kem::MlKem512>(&ML_KEM_512, message)?;
        }

        #[test]
        fn encapsulated_from_a_message_768(message in any::<[u8; 32]>()) {
            encapsulated_from_a_message::<kem::MlKem768>(&ML_KEM_768, message)?;
        }

        #[test]
        fn encapsulated_from_a_message_1024(message in any::<[u8; 32]>()) {
            encapsulated_from_a_message::<kem::MlKem1024>(&ML_KEM_1024, message)?;
        }

        #[test]
        fn encapsulated_by_ours_512(_case in any::<u8>()) {
            encapsulated_by_ours::<kem::MlKem512>(&ML_KEM_512)?;
        }

        #[test]
        fn encapsulated_by_ours_768(_case in any::<u8>()) {
            encapsulated_by_ours::<kem::MlKem768>(&ML_KEM_768)?;
        }

        #[test]
        fn encapsulated_by_ours_1024(_case in any::<u8>()) {
            encapsulated_by_ours::<kem::MlKem1024>(&ML_KEM_1024)?;
        }
    }
}

/// aws-lc's ML-DSA under a context string, which aws-lc-rs does not expose,
/// through aws-lc-sys's `EVP_DigestSign` and `EVP_DigestVerify`.
mod aws_lc_context {
    use core::ptr::{null, null_mut};

    use aws_lc_sys::{
        EVP_DigestSign, EVP_DigestSignInit, EVP_DigestVerify, EVP_DigestVerifyInit, EVP_MD_CTX,
        EVP_MD_CTX_free, EVP_MD_CTX_new, EVP_PKEY, EVP_PKEY_CTX,
        EVP_PKEY_CTX_set1_signature_context_string, EVP_PKEY_free,
        EVP_PKEY_pqdsa_new_raw_private_key,
    };

    pub struct Key(*mut EVP_PKEY);

    impl Key {
        /// The key aws-lc expands from `seed`, under parameter set `nid`.
        pub fn from_seed(nid: i32, seed: &[u8]) -> Self {
            // SAFETY: `seed` is readable for its length.
            let key = unsafe { EVP_PKEY_pqdsa_new_raw_private_key(nid, seed.as_ptr(), seed.len()) };
            assert!(!key.is_null());
            Self(key)
        }

        /// Runs `operation` on a context bound to this key and `context`,
        /// or `None` where aws-lc refuses the context.
        fn with<T>(
            &self,
            context: &[u8],
            init: unsafe extern "C" fn(
                *mut EVP_MD_CTX,
                *mut *mut EVP_PKEY_CTX,
                *const aws_lc_sys::EVP_MD,
                *mut aws_lc_sys::ENGINE,
                *mut EVP_PKEY,
            ) -> core::ffi::c_int,
            operation: impl FnOnce(*mut EVP_MD_CTX) -> T,
        ) -> Option<T> {
            // SAFETY: each pointer is live for the call it is passed to, and
            // the context is freed once.
            unsafe {
                let ctx = EVP_MD_CTX_new();
                let mut pkey_ctx = null_mut();
                let mut result = None;
                if init(ctx, &mut pkey_ctx, null(), null_mut(), self.0) == 1
                    && EVP_PKEY_CTX_set1_signature_context_string(
                        pkey_ctx,
                        context.as_ptr(),
                        context.len(),
                    ) == 1
                {
                    result = Some(operation(ctx));
                }
                EVP_MD_CTX_free(ctx);
                result
            }
        }

        /// Signs `message` under `context`, or `None` if aws-lc refuses.
        pub fn sign(&self, context: &[u8], message: &[u8]) -> Option<Vec<u8>> {
            self.with(context, EVP_DigestSignInit, |ctx| {
                let mut len = 0;
                // SAFETY: a null output asks for the length, and the buffer
                // is as long as that says.
                unsafe {
                    assert_eq!(
                        EVP_DigestSign(ctx, null_mut(), &mut len, message.as_ptr(), message.len()),
                        1
                    );
                    let mut signature = vec![0; len];
                    assert_eq!(
                        EVP_DigestSign(
                            ctx,
                            signature.as_mut_ptr(),
                            &mut len,
                            message.as_ptr(),
                            message.len()
                        ),
                        1
                    );
                    signature.truncate(len);
                    signature
                }
            })
        }

        /// Whether `signature` verifies over `message` under `context`.
        pub fn verify(&self, context: &[u8], message: &[u8], signature: &[u8]) -> bool {
            self.with(context, EVP_DigestVerifyInit, |ctx| {
                // SAFETY: each slice is readable for its length.
                unsafe {
                    EVP_DigestVerify(
                        ctx,
                        signature.as_ptr(),
                        signature.len(),
                        message.as_ptr(),
                        message.len(),
                    ) == 1
                }
            })
            .unwrap_or(false)
        }
    }

    impl Drop for Key {
        fn drop(&mut self) {
            // SAFETY: the key is live, and freed once.
            unsafe { EVP_PKEY_free(self.0) };
        }
    }
}

/// ML-DSA against aws-lc-rs, which runs mldsa-native with the same
/// s2n-bignum kernels, and against RustCrypto's, which shares no code with
/// rind.
macro_rules! ml_dsa_crosschecks {
    ($set:ident, $signing:ident, $verify:ident, $rustcrypto:ident, $nid:ident) => {
        use aws_lc_rs::encoding::{AsDer, AsRawBytes};
        use aws_lc_rs::signature::{KeyPair, PqdsaKeyPair, UnparsedPublicKey, $signing};
        use proptest::collection::vec;
        use proptest::prelude::*;
        use proptest::sample::Index;
        use rind::ml_dsa::{Context, KeyPair as MlDsaKeyPair, PublicKey, $set};

        // Each case makes several signatures, which are slow in a debug
        // build and under emulation.
        proptest! {
            #![proptest_config(ProptestConfig::with_cases(16))]

            #[test]
            fn sign_verify(
                seed in any::<[u8; 32]>(),
                message in vec(any::<u8>(), 0..300),
                flip in any::<Option<Index>>(),
            ) {
                // One seed gives both sides the same key and encodings.
                let theirs = PqdsaKeyPair::from_seed(&$signing, &seed).unwrap();
                let ours = MlDsaKeyPair::<$set>::from_seed(&seed).unwrap();
                let public = theirs.public_key().as_ref();
                let ours_public = ours.public_key();
                prop_assert_eq!(ours_public.as_ref(), public);
                let spki = theirs.public_key().as_der().unwrap();
                let ours_spki = ours_public.to_spki();
                prop_assert_eq!(ours_spki.as_ref(), spki.as_ref());
                let (ours_pkcs8, theirs_pkcs8) = (ours.to_pkcs8(), theirs.to_pkcs8v1().unwrap());
                prop_assert_eq!(ours_pkcs8.as_ref(), theirs_pkcs8.as_ref());

                // Signing is hedged, so each verifies the other's signature
                // rather than matching its bytes.
                let ours_signature = ours.sign(Context::EMPTY, &message).unwrap();
                UnparsedPublicKey::new(&aws_lc_rs::signature::$verify, public)
                    .verify(&message, ours_signature.as_ref())
                    .unwrap();
                let mut signature = vec![0; $signing.signature_len()];
                theirs.sign(&message, &mut signature).unwrap();
                let verifier = PublicKey::<$set>::from_spki(spki.as_ref()).unwrap();
                verifier.verify(Context::EMPTY, &message, &signature).unwrap();

                // Both refuse it with any one bit flipped.
                if let Some(flip) = flip {
                    let bit = flip.index(signature.len() * 8);
                    signature[bit / 8] ^= 1 << (bit % 8);
                    prop_assert!(verifier.verify(Context::EMPTY, &message, &signature).is_err());
                    prop_assert!(
                        UnparsedPublicKey::new(&aws_lc_rs::signature::$verify, public)
                            .verify(&message, &signature)
                            .is_err()
                    );
                }
            }

            /// RustCrypto derives the same public key from the seed, and
            /// each verifies the other's signature and refuses it altered.
            #[test]
            fn oracle(
                seed in any::<[u8; 32]>(),
                context_bytes in vec(any::<u8>(), 0..=255),
                message in vec(any::<u8>(), 0..300),
                flip in any::<Index>(),
            ) {
                let ours = MlDsaKeyPair::<$set>::from_seed(&seed).unwrap();
                let theirs = ml_dsa::ExpandedSigningKey::<ml_dsa::$rustcrypto>::from_seed(&seed.into());
                let their_public = theirs.verifying_key();
                prop_assert_eq!(ours.public_key().as_ref(), &their_public.encode()[..]);

                let context = Context::new(&context_bytes).unwrap();
                let ours_signature = ours.sign(context, &message).unwrap();
                let decoded = ml_dsa::Signature::try_from(ours_signature.as_ref()).unwrap();
                prop_assert!(their_public.verify_with_context(&message, &context_bytes, &decoded));
                let mut signature = theirs.sign_deterministic(&message, &context_bytes).unwrap().encode().to_vec();
                let verifier = ours.public_key();
                verifier.verify(context, &message, &signature).unwrap();

                // The message given in pieces, split at `split`, signs a
                // signature RustCrypto takes, and verifies RustCrypto's.
                let split = flip.index(message.len() + 1);
                let (head, tail) = message.split_at(split.min(message.len()));
                let mut signer = ours.signer(context);
                signer.update(head);
                signer.update(tail);
                let streamed_signature = signer.sign().unwrap();
                let decoded = ml_dsa::Signature::try_from(streamed_signature.as_ref()).unwrap();
                prop_assert!(their_public.verify_with_context(&message, &context_bytes, &decoded));
                let streamed = || {
                    let mut streamed = verifier.verifier(context);
                    streamed.update(head);
                    streamed.update(tail);
                    streamed
                };
                streamed().verify(&signature).unwrap();

                let bit = flip.index(signature.len() * 8);
                signature[bit / 8] ^= 1 << (bit % 8);
                prop_assert!(verifier.verify(context, &message, &signature).is_err());
                prop_assert!(streamed().verify(&signature).is_err());
                let refused = ml_dsa::Signature::try_from(signature.as_slice())
                    .is_ok_and(|signature| their_public.verify_with_context(&message, &context_bytes, &signature));
                prop_assert!(!refused);
            }

            /// aws-lc signs and verifies under a context as rind does, and
            /// neither takes a context past 255 bytes or verifies under a
            /// different one.
            #[test]
            fn context(
                seed in any::<[u8; 32]>(),
                context in vec(any::<u8>(), 0..=255),
                message in vec(any::<u8>(), 0..300),
            ) {
                let theirs = super::aws_lc_context::Key::from_seed(aws_lc_sys::$nid, &seed);
                let ours = MlDsaKeyPair::<$set>::from_seed(&seed).unwrap();
                let public = ours.public_key();

                let context_type = Context::new(&context).unwrap();
                let signature = ours.sign(context_type, &message).unwrap();
                prop_assert!(theirs.verify(&context, &message, signature.as_ref()));
                let signature = theirs.sign(&context, &message).unwrap();
                public.verify(context_type, &message, &signature).unwrap();

                // Dropping its first byte, or adding one to the empty
                // context, makes another context.
                let other_bytes = if context.is_empty() { vec![0] } else { context[1..].to_vec() };
                let other = Context::new(&other_bytes).unwrap();
                prop_assert!(public.verify(other, &message, &signature).is_err());
                prop_assert!(!theirs.verify(&other_bytes, &message, &signature));

                let long = [&context[..], &[0; 256][..]].concat();
                prop_assert!(Context::new(&long).is_err());
                prop_assert!(theirs.sign(&long, &message).is_none());
                prop_assert!(Context::new(&long).is_err());
                prop_assert!(!theirs.verify(&long, &message, &signature));
            }

            /// Both load the other's expanded key, which has no seed, and
            /// sign alike with it.
            #[test]
            fn expanded(seed in any::<[u8; 32]>(), message in vec(any::<u8>(), 0..300)) {
                let theirs = PqdsaKeyPair::from_seed(&$signing, &seed).unwrap();
                let expanded = theirs.private_key().as_raw_bytes().unwrap();
                let expanded = expanded.as_ref();
                let ours = MlDsaKeyPair::<$set>::from_pkcs8(&expanded_pkcs8(
                    theirs_pkcs8_prefix(&theirs),
                    expanded,
                ))
                .unwrap();
                prop_assert!(ours.to_seed().is_none());
                let ours_public = ours.public_key();
                prop_assert_eq!(ours_public.as_ref(), theirs.public_key().as_ref());

                // Ours writes the expanded form, which theirs loads.
                let ours_pkcs8 = ours.to_pkcs8();
                let reloaded = PqdsaKeyPair::from_pkcs8(&$signing, ours_pkcs8.as_ref()).unwrap();
                prop_assert_eq!(reloaded.public_key().as_ref(), theirs.public_key().as_ref());
                let signature = ours.sign(Context::EMPTY, &message).unwrap();
                UnparsedPublicKey::new(&aws_lc_rs::signature::$verify, theirs.public_key().as_ref())
                    .verify(&message, signature.as_ref())
                    .unwrap();
            }
        }

        /// The PKCS#8 v1 header up to the private key, from the seed form
        /// aws-lc writes: version and algorithm identifier.
        fn theirs_pkcs8_prefix(theirs: &PqdsaKeyPair) -> Vec<u8> {
            let pkcs8 = theirs.to_pkcs8v1().unwrap();
            // SEQUENCE { INTEGER 0, AlgorithmIdentifier (13 bytes), ... }
            pkcs8.as_ref()[2..2 + 3 + 13].to_vec()
        }

        /// A PKCS#8 v1 key in RFC 9881's expanded form.
        fn expanded_pkcs8(prefix: Vec<u8>, expanded: &[u8]) -> Vec<u8> {
            let inner = super::der(0x04, expanded);
            let body = [prefix, super::der(0x04, &inner)].concat();
            super::der(0x30, &body)
        }
    };
}

mod ml_dsa_44 {
    ml_dsa_crosschecks!(MlDsa44, ML_DSA_44_SIGNING, ML_DSA_44, MlDsa44, NID_MLDSA44);
}

mod ml_dsa_65 {
    ml_dsa_crosschecks!(MlDsa65, ML_DSA_65_SIGNING, ML_DSA_65, MlDsa65, NID_MLDSA65);
}

mod ml_dsa_87 {
    ml_dsa_crosschecks!(MlDsa87, ML_DSA_87_SIGNING, ML_DSA_87, MlDsa87, NID_MLDSA87);
}
