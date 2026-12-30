// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::marker::PhantomData;

use rind::{
    aead::{self, Aes128Gcm, Aes192Gcm, Aes256Gcm, ChaCha20Poly1305, Nonce, quic},
    hkdf::{legacy::*, *},
    hmac,
};
#[cfg(not(target_os = "none"))]
use rind_test_support::vectors::{Acvp, acvp};

/// SP 800-56C's two-step KDF over HKDF, with the fixed info its groups
/// name: each party's identity and optional ephemeral data, then the
/// output length in bits as 32 bits.
#[test]
fn acvp_kda() {
    for group in acvp("KDA-HKDF-Sp800-56Cr2") {
        assert!(!group.flag("multiExpansion"));
        let config = &group["kdfConfiguration"];
        assert_eq!(config.str("fixedInfoPattern"), "uPartyInfo||vPartyInfo||l");
        assert_eq!(config.str("fixedInfoEncoding"), "concatenation");
        let algorithm = match config.str("hmacAlg") {
            "SHA2-256" => &HKDF_SHA256,
            "SHA2-384" => &HKDF_SHA384,
            "SHA2-512" => &HKDF_SHA512,
            other => panic!("unexpected hash {other}"),
        };
        for test in group.tests() {
            let params = &test["kdfParameter"];
            let mut secret = params.hex("z");
            if group.flag("usesHybridSharedSecret") {
                secret.extend(params.hex("t"));
            }
            let len = params.int("l");
            let mut info = Vec::new();
            for party in [&test["fixedInfoPartyU"], &test["fixedInfoPartyV"]] {
                info.extend(party.hex("partyId"));
                if party.get("ephemeralData").is_some() {
                    info.extend(party.hex("ephemeralData"));
                }
            }
            info.extend((len as u32).to_be_bytes());

            let mut dkm = vec![0; len / 8];
            Salt::new(algorithm, &params.hex("salt"))
                .extract(&secret)
                .fill(&[&info], &mut dkm)
                .unwrap();
            let matches = dkm == test.hex("dkm");
            match group.str("testType") {
                "AFT" => assert!(matches),
                "VAL" => assert_eq!(matches, test.flag("testPassed")),
                other => panic!("unexpected test type {other}"),
            }
        }
    }
}

#[test]
fn rfc9001_initial_secrets() {
    // Appendix A.1: each secret is the pseudorandom key of the next expand.
    let label = |name: &[u8], len: u16| {
        let mut info = len.to_be_bytes().to_vec();
        info.push(6 + name.len() as u8);
        info.extend_from_slice(b"tls13 ");
        info.extend_from_slice(name);
        info.push(0);
        info
    };
    let salt = hex::decode("38762cf7f55934b34d179ae6a4c80cadccbb7f0a").unwrap();
    let initial = Salt::new(&HKDF_SHA256, &salt).extract(&hex::decode("8394c8f03e515708").unwrap());

    let client_in = label(b"client in", 32);
    let client = initial.expand(&[&client_in], &HKDF_SHA256);
    let mut out = [0u8; 16];
    let quic_key = label(b"quic key", 16);
    client.fill(&[&quic_key], &mut out).unwrap();
    assert_eq!(hex::encode(out), "1f369613dd76d5467730efcbe3b1a22d");
    let quic_hp = label(b"quic hp", 16);
    client.fill(&[&quic_hp], &mut out).unwrap();
    assert_eq!(hex::encode(out), "9f50449e04a0e810283a1e9933adedd2");
}

static ALGORITHMS: [&Algorithm; 4] = [&HKDF_SHA1, &HKDF_SHA256, &HKDF_SHA384, &HKDF_SHA512];

#[test]
fn keys_match_filled_bytes() {
    let prk = Salt::new(&HKDF_SHA256, b"salt").extract(b"secret");
    let info: [&[u8]; 2] = [b"label", b"context"];

    fn aead<A: aead::Algorithm<KeyBytes: TryFrom<Vec<u8>>>>(prk: &Prk, info: &[&[u8]]) {
        let mut bytes = vec![0u8; A::KEY_LEN];
        prk.fill(info, &mut bytes).unwrap();
        let bytes = A::KeyBytes::try_from(bytes).ok().unwrap();
        let seal = |key: aead::Key<A>| {
            key.seal_in_place_separate_tag(
                Nonce::assume_unique_for_key([0; 12]),
                &[],
                &mut [0u8; 16],
            )
            .unwrap()
        };
        assert_eq!(
            seal(prk.expand(info, PhantomData::<aead::Key<A>>)).as_ref(),
            seal(aead::Key::new(&bytes)).as_ref(),
        );
    }
    aead::<Aes128Gcm>(&prk, &info);
    aead::<Aes192Gcm>(&prk, &info);
    aead::<Aes256Gcm>(&prk, &info);
    aead::<ChaCha20Poly1305>(&prk, &info);

    fn header<A: quic::QuicAlgorithm<KeyBytes: TryFrom<Vec<u8>>>>(prk: &Prk, info: &[&[u8]]) {
        let mut bytes = vec![0u8; A::KEY_LEN];
        prk.fill(info, &mut bytes).unwrap();
        let bytes = A::KeyBytes::try_from(bytes).ok().unwrap();
        let key = prk.expand(info, PhantomData::<quic::HeaderProtectionKey<A>>);
        assert_eq!(
            key.mask(&[7; 16]),
            quic::HeaderProtectionKey::<A>::new(&bytes).mask(&[7; 16]),
        );
    }
    header::<Aes128Gcm>(&prk, &info);
    header::<Aes256Gcm>(&prk, &info);
    header::<ChaCha20Poly1305>(&prk, &info);

    // Its nonce is random, so each key opens what the other sealed.
    let mut bytes = [0u8; 32];
    prk.fill(&info, &mut bytes).unwrap();
    let derived = prk.expand(&info, PhantomData::<aead::RandomizedNonceKey>);
    let filled = aead::RandomizedNonceKey::new(&bytes);
    for [seal, open] in [[&derived, &filled], [&filled, &derived]] {
        let mut sealed = b"message".to_vec();
        let nonce = seal.seal_in_place_append_tag(&[], &mut sealed).unwrap();
        let opened = open.open_in_place(nonce.as_bytes(), &[], &mut sealed);
        assert_eq!(opened.unwrap(), b"message");
    }

    for algorithm in [
        &hmac::legacy::HMAC_SHA1,
        &hmac::HMAC_SHA256,
        &hmac::HMAC_SHA384,
        &hmac::HMAC_SHA512,
    ] {
        let mut bytes = vec![0u8; algorithm.tag_len()];
        prk.fill(&info, &mut bytes).unwrap();
        let key = prk.expand(&info, algorithm);
        assert_eq!(key.algorithm().tag_len(), algorithm.tag_len());
        assert_eq!(
            hmac::sign(&key, b"message").as_ref(),
            hmac::sign(&hmac::Key::new(algorithm, &bytes), b"message").as_ref()
        );
    }
}

#[cfg_attr(not(target_os = "none"), test)]
pub(crate) fn secret_ikm() {
    // Under `admin/ctgrind`, nothing may branch on or index by the input
    // key material or anything derived from it, including expanded
    // keys, nor on a pseudorandom key loaded from bytes.
    let info: [&[u8]; 1] = [b"info"];
    let derive = |algorithm: &'static Algorithm, ikm: &[u8]| {
        let prk = Salt::new(algorithm, b"salt").extract(ikm);
        let copy = prk.clone();
        let chained = copy.expand(&info, algorithm);
        let mut bytes = [0u8; 100];
        chained.fill(&info, &mut bytes).unwrap();
        let mut loaded = [0u8; 100];
        Prk::new(algorithm, ikm).fill(&info, &mut loaded).unwrap();
        let aead_key = prk.expand(&info, PhantomData::<aead::Key<Aes256Gcm>>);
        let aead_tag = aead_key
            .seal_in_place_separate_tag(Nonce::assume_unique_for_key([0; 12]), &[], &mut [])
            .unwrap();
        let mask = prk
            .expand(&info, PhantomData::<quic::HeaderProtectionKey<Aes128Gcm>>)
            .mask(&[7; 16]);
        let hmac_key = prk.expand(&info, &hmac::HMAC_SHA256);
        let hmac_tag = hmac::sign(&hmac_key, b"message");
        (
            bytes,
            loaded,
            aead_tag.as_ref().to_vec(),
            hmac_tag.as_ref().to_vec(),
            mask,
        )
    };

    for algorithm in ALGORITHMS {
        let mut ikm = [0x5a; 48];
        let wanted = derive(algorithm, &ikm);

        crate::unit::ct::secret_slice(&mut ikm);
        let (mut bytes, mut loaded, mut aead_tag, mut hmac_tag, mut mask) = derive(algorithm, &ikm);
        crate::unit::ct::public_slice(&mut bytes);
        crate::unit::ct::public_slice(&mut loaded);
        crate::unit::ct::public_slice(&mut aead_tag);
        crate::unit::ct::public_slice(&mut hmac_tag);
        crate::unit::ct::public_slice(&mut mask);
        assert_eq!((bytes, loaded, aead_tag, hmac_tag, mask), wanted);
    }
}

#[test]
fn algorithms_are_distinct() {
    crate::unit::assert_distinct(&[&HKDF_SHA1, &HKDF_SHA256, &HKDF_SHA384, &HKDF_SHA512]);
}
