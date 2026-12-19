mod common;
#[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
mod ossl_evp;

use std::hint::black_box;

use common::{Dit, dit};

#[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
mod ossl {
    //! The openssl crate does not yet wrap SLH-DSA key generation.

    /// SLH-DSA requires OpenSSL 3.5 or later at runtime: an older one fails
    /// the row rather than leave it out.
    pub fn require() {
        assert!(
            openssl::version::number() >= 0x3050_0000,
            "openssl's SLH-DSA rows need OpenSSL 3.5 or later, not {}",
            openssl::version::version()
        );
    }
}

// The message every library signs. SLH-DSA signs without rejection, so its
// time does not depend on the randomness each signature draws.
const MESSAGE: &[u8] = b"rind SLH-DSA benchmark message";

/// A RustCrypto key from `N`-byte seeds: its `SigningKey::new` wants a
/// rand_core 0.10 RNG too.
fn rustcrypto_key<P: slh_dsa::ParameterSet, const N: usize>() -> slh_dsa::SigningKey<P> {
    let mut seeds = [[0u8; N]; 3];
    getrandom::fill(seeds.as_flattened_mut()).unwrap();
    slh_dsa::SigningKey::<P>::slh_keygen_internal(&seeds[0], &seeds[1], &seeds[2])
}

// One parameter set's key generation, signing, and verification, each library
// by its own name for the set. aws-lc-rs and libcrux have no SLH-DSA.
macro_rules! slh_dsa {
    (
        $keygen:ident, $sign:ident, $verify:ident, n: $n:literal,
        rind: $rind:ident,
        rustcrypto: $rustcrypto:ident,
        fips205: $fips205:ident,
        openssl: $openssl:literal, $pk_len:literal, $sig_len:literal $(,)?
    ) => {
        // Generate a key pair, and its public key.
        mod $keygen {
            use swole::bench;

            use super::*;

            #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
            fn openssl_keygen() -> ossl_evp::Keygen {
                ossl::require();
                let mut keygen = ossl_evp::Keygen::new($openssl);
                let key = keygen.generate();
                let pub_bytes = ossl_evp::raw_public_key::<$pk_len, _>(&key);
                rind::slh_dsa::PublicKey::<rind::slh_dsa::$rind>::new(&pub_bytes).unwrap();
                keygen
            }

            #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
            #[bench(setup = openssl_keygen)]
            fn openssl(keygen: &mut ossl_evp::Keygen) {
                let key = keygen.generate();
                black_box(ossl_evp::raw_public_key::<$pk_len, _>(&key));
            }

            #[bench]
            fn fips205() {
                black_box(fips205::$fips205::try_keygen().unwrap());
            }

            #[bench]
            fn rustcrypto() {
                black_box(
                    rustcrypto_key::<slh_dsa::$rustcrypto, $n>()
                        .as_ref()
                        .to_bytes(),
                );
            }

            #[bench(setup = dit)]
            fn rind(_dit: &Dit<()>) {
                use rind::slh_dsa::{KeyPair, $rind};
                let key = KeyPair::<$rind>::generate().unwrap();
                black_box(key.public_key());
            }
        }

        // Sign with fresh randomness and the empty context.
        mod $sign {
            use swole::bench;

            use super::*;

            #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
            fn openssl_signer() -> (ossl_evp::DigestSigner<openssl::pkey::Private>, Vec<u8>) {
                ossl::require();
                let key = ossl_evp::Keygen::new($openssl).generate();
                let pub_bytes = ossl_evp::raw_public_key::<$pk_len, _>(&key);
                let mut signer = ossl_evp::DigestSigner::new(key, None);
                let mut sig = vec![0u8; $sig_len];
                let verifier =
                    rind::slh_dsa::PublicKey::<rind::slh_dsa::$rind>::new(&pub_bytes).unwrap();
                for _ in 0..2 {
                    let len = signer.sign_into(MESSAGE, &mut sig);
                    assert_eq!(len, $sig_len);
                    verifier.verify(&[], MESSAGE, &sig).unwrap();
                }
                (signer, sig)
            }

            #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
            #[bench(setup = openssl_signer)]
            fn openssl(
                (signer, sig): &mut (ossl_evp::DigestSigner<openssl::pkey::Private>, Vec<u8>),
            ) {
                let len = signer.sign_into(MESSAGE, sig);
                assert_eq!(len, $sig_len);
                black_box(sig.as_slice());
            }

            fn fips205_key() -> fips205::$fips205::PrivateKey {
                let (_, key) = fips205::$fips205::try_keygen().unwrap();
                key
            }

            #[bench(setup = fips205_key)]
            fn fips205(key: &fips205::$fips205::PrivateKey) {
                use fips205::traits::Signer;
                black_box(key.try_sign(MESSAGE, b"", true).unwrap());
            }

            // RustCrypto's `RandomizedSigner` wants a rand_core 0.10 RNG, so
            // this draws the randomness itself, as the ML-DSA benchmark does
            // for libcrux.
            #[bench(setup = rustcrypto_key::<slh_dsa::$rustcrypto, $n>)]
            fn rustcrypto(key: &slh_dsa::SigningKey<slh_dsa::$rustcrypto>) {
                let mut rnd = [0u8; $n];
                getrandom::fill(&mut rnd).unwrap();
                black_box(key.try_sign_with_context(MESSAGE, b"", Some(&rnd)).unwrap());
            }

            fn rind_key() -> Dit<rind::slh_dsa::KeyPair<rind::slh_dsa::$rind>> {
                use rind::slh_dsa::{KeyPair, $rind};
                Dit::hold(KeyPair::<$rind>::generate().unwrap())
            }

            #[bench(setup = rind_key)]
            fn rind(key: &Dit<rind::slh_dsa::KeyPair<rind::slh_dsa::$rind>>) {
                black_box(key.sign(&[], MESSAGE).unwrap());
            }
        }

        // Verify one signature. Each library parses the public key once,
        // outside the timed call, and the signature in it.
        mod $verify {
            use swole::bench;

            use super::*;

            /// A rind public key, raw and as an SPKI, and a signature it
            /// verifies.
            struct Signed {
                public_key: Vec<u8>,
                spki: Vec<u8>,
                signature: Vec<u8>,
            }

            fn signed() -> Signed {
                use rind::slh_dsa::{KeyPair, $rind};
                let key = KeyPair::<$rind>::generate().unwrap();
                let signature = key.sign(&[], MESSAGE).unwrap();
                let public_key = key.public_key();
                Signed {
                    public_key: public_key.as_ref().to_vec(),
                    spki: public_key.to_spki().as_ref().to_vec(),
                    signature: signature.as_ref().to_vec(),
                }
            }

            #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
            fn openssl_verifier() -> (ossl_evp::DigestVerifier<openssl::pkey::Public>, Vec<u8>) {
                ossl::require();
                let signed = signed();
                let key = openssl::pkey::PKey::public_key_from_der(&signed.spki).unwrap();
                let mut verifier = ossl_evp::DigestVerifier::new(key, None);
                verifier.verify(MESSAGE, &signed.signature);
                verifier.verify(MESSAGE, &signed.signature);
                (verifier, signed.signature)
            }

            #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
            #[bench(setup = openssl_verifier)]
            fn openssl(
                (verifier, signature): &mut (
                    ossl_evp::DigestVerifier<openssl::pkey::Public>,
                    Vec<u8>,
                ),
            ) {
                verifier.verify(MESSAGE, signature);
            }

            fn fips205_key() -> (fips205::$fips205::PublicKey, Vec<u8>) {
                use fips205::traits::SerDes;
                let signed = signed();
                let key = fips205::$fips205::PublicKey::try_from_bytes(
                    signed.public_key.as_slice().try_into().unwrap(),
                )
                .unwrap();
                (key, signed.signature)
            }

            #[bench(setup = fips205_key)]
            fn fips205((key, signature): &(fips205::$fips205::PublicKey, Vec<u8>)) {
                use fips205::traits::Verifier;
                assert!(key.verify(MESSAGE, signature.as_slice().try_into().unwrap(), b""));
            }

            fn rustcrypto_key() -> (slh_dsa::VerifyingKey<slh_dsa::$rustcrypto>, Vec<u8>) {
                let signed = signed();
                let key = slh_dsa::VerifyingKey::<slh_dsa::$rustcrypto>::try_from(
                    signed.public_key.as_slice(),
                )
                .unwrap();
                (key, signed.signature)
            }

            #[bench(setup = rustcrypto_key)]
            fn rustcrypto(
                (key, signature): &(slh_dsa::VerifyingKey<slh_dsa::$rustcrypto>, Vec<u8>),
            ) {
                use slh_dsa::signature::Verifier;
                let signature = slh_dsa::Signature::try_from(signature.as_slice()).unwrap();
                key.verify(MESSAGE, &signature).unwrap();
            }

            fn rind_key() -> Dit<(rind::slh_dsa::PublicKey<rind::slh_dsa::$rind>, Vec<u8>)> {
                use rind::slh_dsa::{PublicKey, $rind};
                let signed = signed();
                Dit::hold((
                    PublicKey::<$rind>::from_spki(&signed.spki).unwrap(),
                    signed.signature,
                ))
            }

            #[bench(setup = rind_key)]
            fn rind(fixture: &Dit<(rind::slh_dsa::PublicKey<rind::slh_dsa::$rind>, Vec<u8>)>) {
                let (key, signature) = &**fixture;
                key.verify(&[], MESSAGE, signature).unwrap();
            }
        }
    };
}

slh_dsa!(
    slhdsa_sha2_128s_keygen, slhdsa_sha2_128s_sign, slhdsa_sha2_128s_verify, n: 16,
    rind: SlhDsaSha2_128s,
    rustcrypto: Sha2_128s,
    fips205: slh_dsa_sha2_128s,
    openssl: c"SLH-DSA-SHA2-128s", 32, 7856,
);

slh_dsa!(
    slhdsa_sha2_128f_keygen, slhdsa_sha2_128f_sign, slhdsa_sha2_128f_verify, n: 16,
    rind: SlhDsaSha2_128f,
    rustcrypto: Sha2_128f,
    fips205: slh_dsa_sha2_128f,
    openssl: c"SLH-DSA-SHA2-128f", 32, 17088,
);

slh_dsa!(
    slhdsa_shake_128s_keygen, slhdsa_shake_128s_sign, slhdsa_shake_128s_verify, n: 16,
    rind: SlhDsaShake128s,
    rustcrypto: Shake128s,
    fips205: slh_dsa_shake_128s,
    openssl: c"SLH-DSA-SHAKE-128s", 32, 7856,
);

slh_dsa!(
    slhdsa_shake_128f_keygen, slhdsa_shake_128f_sign, slhdsa_shake_128f_verify, n: 16,
    rind: SlhDsaShake128f,
    rustcrypto: Shake128f,
    fips205: slh_dsa_shake_128f,
    openssl: c"SLH-DSA-SHAKE-128f", 32, 17088,
);

slh_dsa!(
    slhdsa_sha2_256f_keygen, slhdsa_sha2_256f_sign, slhdsa_sha2_256f_verify, n: 32,
    rind: SlhDsaSha2_256f,
    rustcrypto: Sha2_256f,
    fips205: slh_dsa_sha2_256f,
    openssl: c"SLH-DSA-SHA2-256f", 64, 49856,
);

slh_dsa!(
    slhdsa_shake_256f_keygen, slhdsa_shake_256f_sign, slhdsa_shake_256f_verify, n: 32,
    rind: SlhDsaShake256f,
    rustcrypto: Shake256f,
    fips205: slh_dsa_shake_256f,
    openssl: c"SLH-DSA-SHAKE-256f", 64, 49856,
);

fn main() {
    swole::main();
}
