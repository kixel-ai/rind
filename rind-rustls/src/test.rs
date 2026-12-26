#[cfg(all(target_arch = "wasm32", target_os = "unknown"))]
use wasm_bindgen_test::wasm_bindgen_test as test;

use super::*;

#[test]
fn default_provider_offers_the_default_suites() {
    // On every CPU, with AES instructions or without: `sh/cpu-tiers.sh` denies
    // them, and wasm and the portable backend have none.
    assert_eq!(default_provider().cipher_suites, DEFAULT_CIPHER_SUITES);
}

// Everything rustls's aws-lc-rs provider offers, this crate offers too, in the
// same order.
// Tests build rustls with `tls12`, so its TLS 1.2 suites are there to
// compare.
// aws-lc-rs does not build for wasm.
#[cfg(all(feature = "tls12", not(target_family = "wasm")))]
#[test]
fn aws_lc_rs_parity() {
    use std::vec::Vec;

    use rustls::NamedGroup;
    use rustls::crypto::aws_lc_rs;
    use rustls::pki_types::SignatureVerificationAlgorithm;

    let suites = |suites: &[SupportedCipherSuite]| {
        suites.iter().map(|suite| suite.suite()).collect::<Vec<_>>()
    };
    let groups = |groups: &[&dyn SupportedKxGroup]| {
        groups.iter().map(|group| group.name()).collect::<Vec<_>>()
    };
    // Each algorithm's key and signature identifiers.
    let ids = |algs: &[&dyn SignatureVerificationAlgorithm]| {
        algs.iter()
            .map(|alg| (alg.public_key_alg_id(), alg.signature_alg_id()))
            .collect::<Vec<_>>()
    };

    assert_eq!(
        suites(DEFAULT_CIPHER_SUITES),
        suites(aws_lc_rs::DEFAULT_CIPHER_SUITES)
    );
    assert_eq!(
        suites(ALL_CIPHER_SUITES),
        suites(aws_lc_rs::ALL_CIPHER_SUITES)
    );

    assert_eq!(
        suites(&default_provider().cipher_suites),
        suites(&aws_lc_rs::default_provider().cipher_suites)
    );

    let default = groups(DEFAULT_KX_GROUPS);
    let all = groups(ALL_KX_GROUPS);
    assert_eq!(default, groups(aws_lc_rs::DEFAULT_KX_GROUPS));
    assert_eq!(all, groups(aws_lc_rs::ALL_KX_GROUPS));
    // Pure ML-KEM stays last and out of the defaults.
    let pure_mlkem = [NamedGroup::MLKEM768, NamedGroup::MLKEM1024];
    assert!(all.ends_with(&pure_mlkem));
    assert!(default.iter().all(|group| !pure_mlkem.contains(group)));

    let ours = default_provider().signature_verification_algorithms;
    let theirs = aws_lc_rs::default_provider().signature_verification_algorithms;
    assert_eq!(ids(ours.all), ids(theirs.all));

    let hpke_suites = |suites: &[&dyn rustls::crypto::hpke::Hpke]| {
        suites.iter().map(|suite| suite.suite()).collect::<Vec<_>>()
    };
    assert_eq!(
        hpke_suites(hpke::ALL_SUPPORTED_SUITES),
        hpke_suites(aws_lc_rs::hpke::ALL_SUPPORTED_SUITES)
    );

    // The schemes a ClientHello offers, and the algorithms each verifies with,
    // the first of which is the only one TLS 1.3 uses.
    assert_eq!(ours.supported_schemes(), theirs.supported_schemes());
    for ((scheme, ours), (_, theirs)) in ours.mapping.iter().zip(theirs.mapping) {
        assert_eq!(ids(ours), ids(theirs), "{scheme:?}");
    }
}

// Every public item of rustls's aws-lc-rs provider, doc-hidden ones
// included, has the same name and type here. This fails to compile on a
// divergence.
// aws-lc-rs does not build for wasm.
#[cfg(all(feature = "std", feature = "tls12", not(target_family = "wasm")))]
#[test]
fn aws_lc_rs_items() {
    use rustls::crypto::aws_lc_rs as theirs;

    // An array coerces its fn items to one fn pointer, or fails.
    macro_rules! same {
        ($($($name:ident)::+),* $(,)?) => {
            $(let _ = [crate::$($name)::+, theirs::$($name)::+];)*
        };
    }
    same!(
        default_provider,
        DEFAULT_CIPHER_SUITES,
        ALL_CIPHER_SUITES,
        DEFAULT_KX_GROUPS,
        ALL_KX_GROUPS,
        cipher_suite::TLS13_AES_128_GCM_SHA256,
        cipher_suite::TLS13_AES_256_GCM_SHA384,
        cipher_suite::TLS13_CHACHA20_POLY1305_SHA256,
        cipher_suite::TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256,
        cipher_suite::TLS_ECDHE_ECDSA_WITH_AES_256_GCM_SHA384,
        cipher_suite::TLS_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256,
        cipher_suite::TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256,
        cipher_suite::TLS_ECDHE_RSA_WITH_AES_256_GCM_SHA384,
        cipher_suite::TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256,
        kx_group::X25519,
        kx_group::SECP256R1,
        kx_group::SECP384R1,
        kx_group::X25519MLKEM768,
        kx_group::SECP256R1MLKEM768,
        kx_group::SECP384R1MLKEM1024,
        kx_group::MLKEM768,
        kx_group::MLKEM1024,
        sign::any_supported_type,
        sign::any_ecdsa_type,
        sign::any_eddsa_type,
        Ticketer::new,
    );
    let _ = (Ticketer {}, theirs::Ticketer {});

    macro_rules! same_hpke {
        ($($name:ident),* $(,)?) => {
            $(let _: [&dyn rustls::crypto::hpke::Hpke; 2] = [hpke::$name, theirs::hpke::$name];)*
        };
    }
    same_hpke!(
        DH_KEM_P256_HKDF_SHA256_AES_128,
        DH_KEM_P256_HKDF_SHA256_AES_256,
        DH_KEM_P256_HKDF_SHA256_CHACHA20_POLY1305,
        DH_KEM_P384_HKDF_SHA384_AES_128,
        DH_KEM_P384_HKDF_SHA384_AES_256,
        DH_KEM_P384_HKDF_SHA384_CHACHA20_POLY1305,
        DH_KEM_P521_HKDF_SHA512_AES_128,
        DH_KEM_P521_HKDF_SHA512_AES_256,
        DH_KEM_P521_HKDF_SHA512_CHACHA20_POLY1305,
        DH_KEM_X25519_HKDF_SHA256_AES_128,
        DH_KEM_X25519_HKDF_SHA256_AES_256,
        DH_KEM_X25519_HKDF_SHA256_CHACHA20_POLY1305,
    );
    let _: [&[&dyn rustls::crypto::hpke::Hpke]; 2] = [
        hpke::ALL_SUPPORTED_SUITES,
        theirs::hpke::ALL_SUPPORTED_SUITES,
    ];

    fn rsa_signing_key<K: SigningKey + std::fmt::Debug>(
        _: fn(&PrivateKeyDer<'_>) -> Result<K, rustls::Error>,
    ) {
    }
    rsa_signing_key(sign::RsaSigningKey::new);
    rsa_signing_key(theirs::sign::RsaSigningKey::new);
}

/// rustls's HKDF over each HMAC, which takes the hash's output length
/// from it for a missing salt and IKM, derives what rind's HKDF does.
#[cfg(feature = "tls12")]
#[test]
fn rustls_hkdf_over_each_hmac_matches_rind() {
    use rustls::crypto::hmac::Hmac as _;
    use rustls::crypto::tls13::{Hkdf as _, HkdfUsingHmac};

    use crate::hmac::{HKDF_SHA256, HKDF_SHA384, SHA256, SHA384};

    for (hmac, hkdf, len) in [(&SHA256, &HKDF_SHA256, 32), (&SHA384, &HKDF_SHA384, 48)] {
        assert_eq!(hmac.hash_output_len(), len);
        let rustls = HkdfUsingHmac(hmac);
        for salt in [None, Some(&b"salt"[..])] {
            let ours = hkdf.extract_from_zero_ikm(salt);
            let theirs = rustls.extract_from_zero_ikm(salt);
            assert_eq!(ours.hash_len(), theirs.hash_len());
            let mut secret = [[0u8; 100]; 2];
            ours.expand_slice(&[b"info"], &mut secret[0]).unwrap();
            theirs.expand_slice(&[b"info"], &mut secret[1]).unwrap();
            assert_eq!(secret[0], secret[1], "{len} {salt:?}");
        }
    }
}
