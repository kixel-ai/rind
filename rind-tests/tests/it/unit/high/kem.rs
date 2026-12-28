// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

#[cfg(target_os = "none")]
use alloc::vec::Vec;

use rind::Error;
use rind::kem::*;
#[cfg(not(target_os = "none"))]
use rind_test_support::vectors::{Acvp, ExpectedResult, acvp, cctv, wycheproof};
#[cfg(not(target_os = "none"))]
use serde::Deserialize;

use crate::unit::ct;

/// Runs the generic test `f` for every parameter set.
macro_rules! each_set {
    ($f:ident) => {
        $f::<MlKem512>();
        $f::<MlKem768>();
        $f::<MlKem1024>();
    };
}

#[cfg(not(target_os = "none"))]
#[derive(Deserialize, Debug)]
struct KemTest {
    #[serde(rename = "tcId")]
    id: usize,
    #[serde(default, with = "hex::serde")]
    seed: Vec<u8>,
    #[serde(default, with = "hex::serde")]
    ek: Vec<u8>,
    #[serde(default, with = "hex::serde")]
    dk: Vec<u8>,
    #[serde(default, with = "hex::serde")]
    m: Vec<u8>,
    #[serde(default, with = "hex::serde")]
    c: Vec<u8>,
    #[serde(default, rename = "K", with = "hex::serde")]
    k: Vec<u8>,
    result: ExpectedResult,
}

fn name<A: MlKem>() -> &'static str {
    match A::K {
        2 => "ML-KEM-512",
        3 => "ML-KEM-768",
        4 => "ML-KEM-1024",
        _ => unreachable!(),
    }
}

/// The parameter set's size, as file names spell it: `512`, `768`, or
/// `1024`.
fn size<A: MlKem>() -> &'static str {
    name::<A>().trim_start_matches("ML-KEM-")
}

fn secret_bytes<A: Algorithm>(secret: &SharedSecret<A>) -> Vec<u8> {
    let mut bytes = secret.as_ref().to_vec();
    ct::public_slice(&mut bytes);
    bytes
}

/// The encapsulation of `m` to `key`, through the public [`Message`]:
/// its secret and ciphertext.
fn encaps<A: MlKem>(key: &EncapsulationKey<A>, m: &[u8]) -> (Vec<u8>, Ciphertext<A>) {
    let mut m: [u8; 32] = m.try_into().unwrap();
    let (ciphertext, secret) = Message::from_random_bytes(&mut m).encapsulate(key);
    (secret_bytes(&secret), ciphertext)
}

/// The expanded decapsulation key `dk`, or `None` if rind refuses it.
fn expanded<A: MlKem>(dk: &[u8]) -> Option<DecapsulationKey<A>> {
    DecapsulationKey::new(dk).ok()
}

fn decapsulate<A: Algorithm>(key: &DecapsulationKey<A>, c: &[u8]) -> Result<Vec<u8>, Error> {
    Ciphertext::new(c).map(|c| secret_bytes(&key.decapsulate(&c)))
}

/// A cloned ciphertext decapsulates to the same secret.
#[cfg_attr(not(target_os = "none"), test)]
pub(crate) fn cloned_ciphertext_decapsulates() {
    fn check<A: Algorithm>() {
        let key = DecapsulationKey::<A>::generate().unwrap();
        let (ciphertext, secret) = key.public_key().encapsulate().unwrap();
        let clone = ciphertext.clone();
        assert_eq!(clone.as_ref(), ciphertext.as_ref());
        assert_eq!(
            secret_bytes(&key.decapsulate(&clone)),
            secret_bytes(&secret)
        );
    }
    each_set!(check);
}

/// Under `admin/ctgrind`, memcheck checks loading a key from its seed or
/// its expanded form, and copying its retained seed back out.
#[cfg_attr(not(target_os = "none"), test)]
pub(crate) fn keys_load_in_constant_time() {
    fn check<A: MlKem>() {
        let mut seed = [0x5a; 64];
        ct::secret_slice(&mut seed);
        let key = DecapsulationKey::<A>::from_seed(&seed).unwrap();
        assert_eq!(
            ct::into_public(key.to_seed().unwrap()).as_ref(),
            &[0x5a; 64]
        );
        let mut expanded = key.to_bytes().as_ref().to_vec();
        ct::secret_slice(&mut expanded);
        let loaded = DecapsulationKey::<A>::new(&expanded).unwrap();
        let (ciphertext, secret) = key.public_key().encapsulate().unwrap();
        assert_eq!(
            secret_bytes(&loaded.decapsulate(&ciphertext)),
            secret_bytes(&secret)
        );
    }
    each_set!(check);
}

#[test]
fn wycheproof_keygen() {
    fn check<A: MlKem>() {
        let file = format!("mlkem_{}_keygen_seed_test.json", size::<A>());
        for test in wycheproof::<KemTest>(&file) {
            assert_eq!(test.result, ExpectedResult::Valid, "{}", test.id);
            let key = DecapsulationKey::<A>::from_seed(&test.seed).unwrap();
            assert_eq!(ct::into_public(key.to_bytes()).as_ref(), &test.dk);
            assert_eq!(key.public_key().as_ref(), &test.ek);
            assert_eq!(key.to_seed().unwrap().as_ref(), &test.seed);
            // The expanded key loads back to the same key, without its
            // seed.
            let loaded = DecapsulationKey::<A>::new(&test.dk).unwrap();
            assert_eq!(loaded.public_key().as_ref(), &test.ek);
            assert!(loaded.to_seed().is_none());
            assert_eq!(ct::into_public(loaded.to_bytes()).as_ref(), &test.dk);
        }
    }
    each_set!(check);
}

#[test]
fn wycheproof_encaps() {
    fn check<A: MlKem>() {
        let file = format!("mlkem_{}_encaps_test.json", size::<A>());
        for test in wycheproof::<KemTest>(&file) {
            let result = EncapsulationKey::<A>::new(&test.ek).map(|key| encaps(&key, &test.m));
            match (test.result, &result) {
                (ExpectedResult::Valid, Ok((secret, ciphertext))) => {
                    assert_eq!(secret, &test.k, "{}", test.id);
                    assert_eq!(ciphertext.as_ref(), &test.c, "{}", test.id);
                }
                (ExpectedResult::Invalid, Err(Error::KeyRejected(_))) => {}
                _ => panic!("{}: expected {:?} got {:?}", test.id, test.result, result),
            }
        }
    }
    each_set!(check);
}

// FIPS 203's own encapsulation vectors, through the public message type.
#[test]
fn acvp_encapsulation_through_the_public_message() {
    fn check<A: MlKem>(group: &serde_json::Value) {
        for test in group.tests() {
            let key = EncapsulationKey::<A>::new(&test.hex("ek")).unwrap();
            let (secret, ciphertext) = encaps(&key, &test.hex("m"));
            assert_eq!(secret, test.hex("k"));
            assert_eq!(ciphertext.as_ref(), &test.hex("c")[..]);
        }
    }

    let mut sets = Vec::new();
    for group in acvp("ML-KEM-encapDecap-FIPS203-tr1") {
        if group.str("function") != "encapsulation" || group.str("keyFormat") != "none" {
            continue;
        }
        let set = group.str("parameterSet");
        match set {
            "ML-KEM-512" => check::<MlKem512>(&group),
            "ML-KEM-768" => check::<MlKem768>(&group),
            "ML-KEM-1024" => check::<MlKem1024>(&group),
            other => panic!("unexpected parameter set {other}"),
        }
        sets.push(set.to_string());
    }
    sets.sort();
    sets.dedup();
    assert_eq!(sets, ["ML-KEM-1024", "ML-KEM-512", "ML-KEM-768"]);
}

// The same message to the same key encapsulates the same secret, and the
// holder decapsulates it; a different message does not.
#[test]
fn a_message_fixes_the_encapsulation() {
    fn check<A: MlKem>() {
        let key = DecapsulationKey::<A>::generate().unwrap();
        let message = |byte: u8| Message::from_random_bytes(&mut [byte; 32]);
        let (c1, k1) = message(0x3c).encapsulate(key.public_key());
        let (c2, k2) = message(0x3c).encapsulate(key.public_key());
        let (c3, k3) = message(0xc3).encapsulate(key.public_key());
        assert_eq!(c1.as_ref(), c2.as_ref());
        assert_ne!(c1.as_ref(), c3.as_ref());
        let (k1, k2, k3) = (secret_bytes(&k1), secret_bytes(&k2), secret_bytes(&k3));
        assert_eq!(k1, k2);
        assert_ne!(k1, k3);
        assert_eq!(secret_bytes(&key.decapsulate(&c1)), k1);
        assert_eq!(secret_bytes(&key.decapsulate(&c3)), k3);
    }
    each_set!(check);
}

// Taking the bytes leaves the caller none to reuse. That the message is
// zero in every byte once dropped is checked in `tests/zeroing.rs`.
#[test]
fn a_message_takes_the_callers_bytes() {
    let mut bytes = [0x5a; 32];
    let _message = Message::from_random_bytes(&mut bytes);
    assert_eq!(bytes, [0; 32]);
}

// Debug prints none of the secret, so two messages print alike.
#[test]
fn a_message_does_not_debug_print_its_bytes() {
    let shown = |byte| format!("{:?}", Message::from_random_bytes(&mut [byte; 32]));
    assert_eq!(shown(0x5a), shown(0xa5));
}

// Decapsulation from the expanded key, which `DecapsulationKey::new`
// refuses where Wycheproof calls it invalid.
#[test]
fn wycheproof_semi_expanded_decaps() {
    fn check<A: MlKem>() {
        let file = format!("mlkem_{}_semi_expanded_decaps_test.json", size::<A>());
        for test in wycheproof::<KemTest>(&file) {
            let Some(key) = expanded::<A>(&test.dk) else {
                assert_eq!(test.result, ExpectedResult::Invalid, "{}", test.id);
                continue;
            };
            assert_eq!(key.public_key().as_ref(), &test.ek, "{}", test.id);
            let result = decapsulate(&key, &test.c);
            match (test.result, &result) {
                (ExpectedResult::Valid, Ok(secret)) => assert_eq!(secret, &test.k, "{}", test.id),
                (ExpectedResult::Invalid, Err(Error::WrongLength)) => {}
                _ => panic!("{}: expected {:?} got {:?}", test.id, test.result, result),
            }
        }
    }
    each_set!(check);
}

// CCTV's keys come from FIPS 203's draft, whose key generation lacked
// `k` in `G(d || k)`, so these check encapsulation and decapsulation,
// which the final standard kept, from the encoded keys.
#[cfg(not(target_os = "none"))]
fn cctv_encaps_decaps<A: MlKem>(record: &[(String, Vec<u8>)]) {
    let ek = EncapsulationKey::<A>::new(cctv_value(record, "ek")).unwrap();
    let (secret, ciphertext) = encaps(&ek, cctv_value(record, "m"));
    assert_eq!(ciphertext.as_ref(), cctv_value(record, "c"));
    assert_eq!(secret, cctv_value(record, "K"));

    let dk = expanded::<A>(cctv_value(record, "dk")).unwrap();
    assert_eq!(dk.public_key().as_ref(), cctv_value(record, "ek"));
    let secret = decapsulate(&dk, cctv_value(record, "c")).unwrap();
    assert_eq!(secret, cctv_value(record, "K"));
}

// One key's every intermediate value, of which we check the results.
#[test]
fn cctv_intermediate() {
    fn check<A: MlKem>() {
        for record in cctv_records(&format!("ML-KEM/intermediate/{}.txt", name::<A>())) {
            cctv_encaps_decaps::<A>(&record);
        }
    }
    each_set!(check);
}

// Keys whose matrix needs over 575 bytes of SHAKE-128 to sample.
#[test]
fn cctv_unlucky_sample() {
    fn check<A: MlKem>() {
        for record in cctv_records(&format!("ML-KEM/unluckysample/{}.txt", name::<A>())) {
            cctv_encaps_decaps::<A>(&record);
        }
    }
    each_set!(check);
}

// A ciphertext that matches the re-encryption up to a zero byte, which a
// `strcmp` comparison would accept.
#[test]
fn cctv_strcmp() {
    fn check<A: MlKem>() {
        for record in cctv_records(&format!("ML-KEM/strcmp/{}.txt", name::<A>())) {
            let key = expanded::<A>(cctv_value(&record, "dk")).unwrap();
            let secret = decapsulate(&key, cctv_value(&record, "c")).unwrap();
            assert_eq!(secret, cctv_value(&record, "K"));
        }
    }
    each_set!(check);
}

// BoringSSL's EVP tests: rind has the raw encodings, not the SPKI or
// PKCS#8 ones, so of the keys it takes the seeds.
#[test]
fn boringssl_evp() {
    use rind_test_support::vectors::file_test::tests;

    fn check<A: MlKem>() {
        let mut keys = std::collections::HashMap::new();
        for test in tests("boringssl/crypto/evp/test/mlkem_tests.txt") {
            if test.get("Algorithm").is_some_and(|alg| alg != name::<A>()) {
                continue;
            }
            if let Some(name) = test.get("Key") {
                if test.get("Error").is_some() {
                    continue;
                }
                let seed = match test.get("PrivateSeed") {
                    Some(_) => test.bytes("PrivateSeed"),
                    // A seed-only PKCS#8 key ends in its 64-byte seed.
                    None => test.bytes("PKCS8")[22..].to_vec(),
                };
                let key = DecapsulationKey::<A>::from_seed(&seed).unwrap();
                if test.get("RawPublic").is_some() {
                    assert_eq!(key.public_key().as_ref(), test.bytes("RawPublic"), "{test}");
                }
                keys.insert(name.to_string(), key);
            } else if let Some(name) = test.get("Decapsulate") {
                // Each key's tests follow its own `Key` line.
                let Some(key) = keys.get(name.trim_end_matches("/Private")) else {
                    continue;
                };
                let result = decapsulate(key, &test.bytes("Input"));
                match test.get("DecapsulateFail") {
                    Some(_) => assert_eq!(result, Err(Error::WrongLength), "{test}"),
                    None => assert_eq!(result, Ok(test.bytes("Output")), "{test}"),
                }
            } else if let Some(name) = test.get("Encapsulate") {
                let Some(key) = keys.get(name) else {
                    continue;
                };
                let ek = key.public_key();
                if test.get("Entropy").is_none() {
                    let (ciphertext, secret) = ek.encapsulate().unwrap();
                    let decapsulated = key.decapsulate(&ciphertext);
                    assert_eq!(secret_bytes(&decapsulated), secret_bytes(&secret), "{test}");
                    continue;
                }
                let (secret, ciphertext) = encaps(ek, &test.bytes("Entropy"));
                assert_eq!(ciphertext.as_ref(), test.bytes("Ciphertext"), "{test}");
                assert_eq!(secret, test.bytes("Secret"), "{test}");
            } else if let Some(name) = test.get("EncapsulateDecapsulate") {
                let Some(key) = keys.get(name.trim_end_matches("/Private")) else {
                    continue;
                };
                let (ciphertext, secret) = key.public_key().encapsulate().unwrap();
                let decapsulated = key.decapsulate(&ciphertext);
                assert_eq!(secret_bytes(&decapsulated), secret_bytes(&secret), "{test}");
            } else {
                panic!("{test}: unexpected test");
            }
        }
        assert!(!keys.is_empty(), "{}", name::<A>());
    }
    check::<MlKem768>();
    check::<MlKem1024>();
}

/// The bytes of the seed `key` exports.
fn seed_bytes<A: Algorithm>(key: &DecapsulationKey<A>) -> Vec<u8> {
    let mut bytes = key.to_seed().unwrap().as_ref().to_vec();
    ct::public_slice(&mut bytes);
    bytes
}

// A ciphertext whose X25519 share has a small order gives the zero X25519
// secret, which the draft's combiner takes as it is: decapsulation cannot
// fail, and the secret still binds the ciphertext and both public keys.
#[test]
fn xwing_decapsulates_small_order_shares() {
    let key = DecapsulationKey::<XWing>::from_seed(&[9; 32]).unwrap();
    let (ciphertext, secret) = key.public_key().encapsulate().unwrap();
    let secret = secret_bytes(&secret);
    let mut tampered = ciphertext.as_ref().to_vec();
    tampered[1088..].fill(0);
    let rejected = decapsulate(&key, &tampered).unwrap();
    assert_ne!(rejected, secret);
    assert_eq!(decapsulate(&key, &tampered).unwrap(), rejected);
    // u = 1, another small-order point, also gives the zero X25519 secret.
    tampered[1088] = 1;
    assert_ne!(decapsulate(&key, &tampered).unwrap(), rejected);

    // Encapsulating to a key with a zero X25519 half works too.
    let mut zero_half = key.public_key().as_ref().to_vec();
    zero_half[1184..].fill(0);
    let ek = EncapsulationKey::<XWing>::new(&zero_half).unwrap();
    let (ciphertext, secret) = ek.encapsulate().unwrap();
    assert_eq!(ciphertext.as_ref().len(), 1120);
    assert_eq!(secret_bytes(&secret).len(), 32);
}

// Under `admin/ctgrind`, memcheck fails this if X-Wing's key generation,
// seed export and load, encapsulation, or decapsulation (with a ciphertext
// it accepts and one it rejects) branches on or indexes by the seed or a
// secret derived from it. Nothing secret is compared until the end.
#[cfg_attr(not(target_os = "none"), test)]
pub(crate) fn xwing_stays_secret() {
    let key = DecapsulationKey::<XWing>::generate().unwrap();
    let (ciphertext, secret) = key.public_key().encapsulate().unwrap();
    let decapsulated = key.decapsulate(&ciphertext);

    let seed = key.to_seed().unwrap();
    let loaded = DecapsulationKey::<XWing>::from_seed(seed.as_ref()).unwrap();
    let again = loaded.decapsulate(&ciphertext);

    let mut bytes = ciphertext.as_ref().to_vec();
    bytes[0] ^= 1;
    let rejected = key.decapsulate(&Ciphertext::new(&bytes).unwrap());
    let mut bytes = ciphertext.as_ref().to_vec();
    bytes[1100] ^= 1;
    let altered = key.decapsulate(&Ciphertext::new(&bytes).unwrap());

    let secret = secret_bytes(&secret);
    assert_eq!(secret_bytes(&decapsulated), secret);
    assert_eq!(secret_bytes(&again), secret);
    assert_ne!(secret_bytes(&rejected), secret);
    assert_ne!(secret_bytes(&altered), secret);
    assert_eq!(loaded.public_key().as_ref(), key.public_key().as_ref());
    assert_eq!(seed_bytes(&loaded), seed_bytes(&key));
}

// X-Wing against the two other Rust implementations of the draft that
// carry its combiner: libcrux-kem and RustCrypto's x-wing (aws-lc-rs has
// none). Both are fed the same seeds and `eseed`s, and what each makes of
// them is compared byte for byte, in both directions.
#[cfg(not(any(miri, target_family = "wasm", target_os = "none")))]
mod xwing_crosscheck {
    use libcrux_kem::Algorithm as LibcruxAlgorithm;
    use x_wing::{Decapsulate, Decapsulator, KeyExport, TryDecapsulate};

    use super::*;

    const ROUNDS: usize = 24;

    fn random_bytes<const N: usize>() -> [u8; N] {
        let mut bytes = [0; N];
        getrandom::fill(&mut bytes).unwrap();
        bytes
    }

    fn rustcrypto_ciphertext(bytes: &[u8]) -> x_wing::Ciphertext {
        bytes.try_into().unwrap()
    }

    // The public key agrees for the same seed. Both oracles use the same
    // encapsulation randomness, and all three recover the same secret.
    #[test]
    fn xwing_matches_libcrux_and_rustcrypto() {
        for _ in 0..ROUNDS {
            let seed = random_bytes::<32>();
            let eseed = random_bytes::<64>();

            let ours = DecapsulationKey::<XWing>::from_seed(&seed).unwrap();
            let (libcrux_sk, libcrux_pk) =
                libcrux_kem::key_gen_derand(LibcruxAlgorithm::XWingKemDraft06, &seed).unwrap();
            let rustcrypto = x_wing::DecapsulationKey::from(seed);
            let rustcrypto_pk = rustcrypto.encapsulation_key();

            let pk = ours.public_key().as_ref().to_vec();
            assert_eq!(pk, libcrux_pk.encode());
            assert_eq!(pk, rustcrypto_pk.to_bytes().as_slice());
            assert_eq!(libcrux_sk.encode(), seed);
            assert_eq!(rustcrypto.as_bytes(), &seed);

            let (libcrux_ss, libcrux_ct) = libcrux_pk.encapsulate_derand(&eseed).unwrap();
            let (rustcrypto_ct, rustcrypto_ss) =
                rustcrypto_pk.encapsulate_deterministic(&(&eseed[..]).try_into().unwrap());
            let ciphertext = libcrux_ct.encode();
            let secret = libcrux_ss.encode();
            assert_eq!(ciphertext, rustcrypto_ct.as_slice());
            assert_eq!(secret, rustcrypto_ss.as_slice());
            assert_eq!(decapsulate(&ours, &ciphertext).unwrap(), secret);
            assert_eq!(
                libcrux_ct.decapsulate(&libcrux_sk).unwrap().encode(),
                secret
            );
            assert_eq!(rustcrypto.decapsulate(&rustcrypto_ct).as_slice(), secret);
        }
    }

    // The public API in both directions: what libcrux-kem and x-wing
    // encapsulate to our key we decapsulate, and what we encapsulate to
    // their keys they decapsulate.
    #[test]
    fn xwing_interoperates() {
        for _ in 0..ROUNDS {
            let ours = DecapsulationKey::<XWing>::generate().unwrap();
            let seed = seed_bytes(&ours);
            let pk = ours.public_key().as_ref().to_vec();

            // Theirs to ours.
            let libcrux_pk =
                libcrux_kem::PublicKey::decode(LibcruxAlgorithm::XWingKemDraft06, &pk).unwrap();
            let (ss, ct) = libcrux_pk
                .encapsulate_derand(&random_bytes::<64>())
                .unwrap();
            assert_eq!(decapsulate(&ours, &ct.encode()).unwrap(), ss.encode());
            let rustcrypto_pk = x_wing::EncapsulationKey::try_from(&pk[..]).unwrap();
            let (ct, ss) = rustcrypto_pk.encapsulate_deterministic(&random_bytes::<64>().into());
            assert_eq!(decapsulate(&ours, ct.as_slice()).unwrap(), ss.as_slice());

            // Ours to theirs.
            let (ciphertext, secret) = ours.public_key().encapsulate().unwrap();
            let secret = secret_bytes(&secret);
            let (libcrux_sk, _) =
                libcrux_kem::key_gen_derand(LibcruxAlgorithm::XWingKemDraft06, &seed).unwrap();
            let theirs =
                libcrux_kem::Ct::decode(LibcruxAlgorithm::XWingKemDraft06, ciphertext.as_ref())
                    .unwrap();
            assert_eq!(theirs.decapsulate(&libcrux_sk).unwrap().encode(), secret);
            let rustcrypto =
                x_wing::DecapsulationKey::from(<[u8; 32]>::try_from(&seed[..]).unwrap());
            assert_eq!(
                rustcrypto
                    .decapsulate(&rustcrypto_ciphertext(ciphertext.as_ref()))
                    .as_slice(),
                secret
            );
        }
    }

    // A ciphertext with one byte altered in its ML-KEM or X25519 part
    // decapsulates to the same secret in all three: the implicit
    // rejection of FIPS 203 for the first, the changed X25519 point for
    // the second.
    #[test]
    fn xwing_matches_on_altered_ciphertexts() {
        for i in 0..ROUNDS {
            let ours = DecapsulationKey::<XWing>::generate().unwrap();
            let seed = seed_bytes(&ours);
            let (ciphertext, _) = ours.public_key().encapsulate().unwrap();
            let (libcrux_sk, _) =
                libcrux_kem::key_gen_derand(LibcruxAlgorithm::XWingKemDraft06, &seed).unwrap();
            let rustcrypto =
                x_wing::DecapsulationKey::from(<[u8; 32]>::try_from(&seed[..]).unwrap());

            let mut bytes = ciphertext.as_ref().to_vec();
            // Both ends of each part, and the middle of the first.
            let at = [0, 1, 500, 1087, 1088, 1100, 1118, 1119][i % 8];
            bytes[at] ^= 1 << (i % 8);

            let secret = decapsulate(&ours, &bytes).unwrap();
            let theirs =
                libcrux_kem::Ct::decode(LibcruxAlgorithm::XWingKemDraft06, &bytes).unwrap();
            assert_eq!(
                theirs.decapsulate(&libcrux_sk).unwrap().encode(),
                secret,
                "{at}"
            );
            assert_eq!(
                rustcrypto
                    .decapsulate(&rustcrypto_ciphertext(&bytes))
                    .as_slice(),
                secret,
                "{at}"
            );
        }
    }

    // A key whose ML-KEM half fails the modulus check is refused by all
    // three; one with any X25519 half (here, zero) is taken by all three,
    // and rind can encapsulate to it.
    #[test]
    fn xwing_matches_on_malformed_keys() {
        let key = DecapsulationKey::<XWing>::generate().unwrap();
        let pk = key.public_key().as_ref().to_vec();

        let mut bad = pk.clone();
        bad[..2].copy_from_slice(&[0xff, 0x0f]);
        assert!(EncapsulationKey::<XWing>::new(&bad).is_err());
        assert!(libcrux_kem::PublicKey::decode(LibcruxAlgorithm::XWingKemDraft06, &bad).is_err());
        assert!(x_wing::EncapsulationKey::try_from(&bad[..]).is_err());

        let mlkem =
            ml_kem::DecapsulationKey::<ml_kem::MlKem768>::from_seed(random_bytes::<64>().into());
        let mut zero = mlkem.encapsulation_key().to_bytes().to_vec();
        zero.extend_from_slice(&[0; 32]);
        assert!(libcrux_kem::PublicKey::decode(LibcruxAlgorithm::XWingKemDraft06, &zero).is_ok());
        assert!(x_wing::EncapsulationKey::try_from(&zero[..]).is_ok());
        let (ct, ss) = EncapsulationKey::<XWing>::new(&zero)
            .unwrap()
            .encapsulate()
            .unwrap();
        // Reconstruct the draft's combiner independently for this random
        // ciphertext. Both the X25519 share and its shared secret are zero.
        use sha3::digest::Update;
        let (ct_m, ct_x) = ct.as_ref().split_at(1088);
        let ss_m = mlkem.decapsulate(ct_m.try_into().unwrap());
        let combined = sha3::Sha3_256::default()
            .chain(ss_m)
            .chain([0; 32])
            .chain(ct_x)
            .chain([0; 32])
            .chain(br"\.//^\");
        assert_eq!(
            secret_bytes(&ss),
            sha3::Digest::finalize(combined).as_slice()
        );

        for len in [0, 1215, 1217] {
            let mut wrong = pk.clone();
            wrong.resize(len, 0);
            assert!(EncapsulationKey::<XWing>::new(&wrong).is_err());
            assert!(
                libcrux_kem::PublicKey::decode(LibcruxAlgorithm::XWingKemDraft06, &wrong).is_err()
            );
            assert!(x_wing::EncapsulationKey::try_from(&wrong[..]).is_err());
        }
    }

    // The draft leaves a ciphertext whose X25519 share gives the zero
    // secret open. We follow its text as x-wing's plain key does: the
    // secret is derived with the zero. libcrux-kem and x-wing's
    // `RejectNonContrib` key refuse it instead.
    #[test]
    fn xwing_non_contributory_shares() {
        let ours = DecapsulationKey::<XWing>::generate().unwrap();
        let seed = seed_bytes(&ours);
        let (ciphertext, _) = ours.public_key().encapsulate().unwrap();
        let mut bytes = ciphertext.as_ref().to_vec();
        bytes[1088..].fill(0);

        let plain = x_wing::DecapsulationKey::from(<[u8; 32]>::try_from(&seed[..]).unwrap());
        assert_eq!(
            decapsulate(&ours, &bytes).unwrap(),
            plain.decapsulate(&rustcrypto_ciphertext(&bytes)).as_slice()
        );

        let strict = x_wing::DecapsulationKeyRejectNonContrib::from(
            <[u8; 32]>::try_from(&seed[..]).unwrap(),
        );
        assert!(
            strict
                .try_decapsulate(&rustcrypto_ciphertext(&bytes))
                .is_err()
        );
        let (libcrux_sk, _) =
            libcrux_kem::key_gen_derand(LibcruxAlgorithm::XWingKemDraft06, &seed).unwrap();
        let theirs = libcrux_kem::Ct::decode(LibcruxAlgorithm::XWingKemDraft06, &bytes).unwrap();
        assert!(theirs.decapsulate(&libcrux_sk).is_err());
    }
}

#[cfg(not(any(miri, target_family = "wasm", target_os = "none")))]
mod crosscheck {
    use aws_lc_rs::kem::{self, AlgorithmId, ML_KEM_512, ML_KEM_768, ML_KEM_1024};
    use proptest::prelude::*;
    use proptest::sample::Index;

    use super::*;

    fn algorithm<A: MlKem>() -> &'static kem::Algorithm<AlgorithmId> {
        match A::K {
            2 => &ML_KEM_512,
            3 => &ML_KEM_768,
            4 => &ML_KEM_1024,
            _ => unreachable!(),
        }
    }

    // We decapsulate what aws-lc-rs encapsulates to our key, and so
    // does aws-lc-rs holding our serialized key. With one byte of the
    // ciphertext altered, both give the same implicit-rejection secret.
    fn encapsulated_by_theirs<A: MlKem>(alter: Option<(Index, u8)>) -> Result<(), TestCaseError> {
        let ours = DecapsulationKey::<A>::generate().unwrap();
        let theirs =
            kem::DecapsulationKey::new(algorithm::<A>(), ct::into_public(ours.to_bytes()).as_ref())
                .unwrap();
        let (ciphertext, secret) =
            kem::EncapsulationKey::new(algorithm::<A>(), ours.public_key().as_ref())
                .unwrap()
                .encapsulate()
                .unwrap();

        let mut ciphertext = ciphertext.as_ref().to_vec();
        if let Some((index, xor)) = alter {
            let index = index.index(ciphertext.len());
            ciphertext[index] ^= xor;
        }
        let theirs_secret = theirs
            .decapsulate(kem::Ciphertext::from(&ciphertext[..]))
            .unwrap();
        let ours_secret = decapsulate(&ours, &ciphertext).unwrap();
        prop_assert_eq!(&ours_secret[..], theirs_secret.as_ref());
        prop_assert_eq!(&ours_secret[..] == secret.as_ref(), alter.is_none());
        Ok(())
    }

    // aws-lc-rs's key, generated there and loaded here from its expanded
    // encoding, decapsulates what aws-lc-rs encapsulates to it as
    // aws-lc-rs does, and encodes back to the same bytes.
    fn loaded_from_theirs<A: MlKem>() -> Result<(), TestCaseError> {
        let theirs = kem::DecapsulationKey::generate(algorithm::<A>()).unwrap();
        let bytes = theirs.key_bytes().unwrap();
        let ours = DecapsulationKey::<A>::new(bytes.as_ref()).unwrap();
        prop_assert!(ours.to_seed().is_none());
        let encoded = ct::into_public(ours.to_bytes());
        prop_assert_eq!(encoded.as_ref(), bytes.as_ref());
        let public = theirs.encapsulation_key().unwrap();
        let public_bytes = public.key_bytes().unwrap();
        prop_assert_eq!(ours.public_key().as_ref(), public_bytes.as_ref());
        let (ciphertext, secret) = public.encapsulate().unwrap();
        prop_assert_eq!(
            &decapsulate(&ours, ciphertext.as_ref()).unwrap()[..],
            secret.as_ref()
        );
        Ok(())
    }

    /// RustCrypto's ML-KEM, which shares no code with any tier rind
    /// runs, from the same seed and message: the same keys, ciphertext,
    /// and secret, and the same implicit-rejection secret for a
    /// ciphertext with one byte altered.
    macro_rules! matches_rustcrypto {
        ($ours:ty, $theirs:ty, $seed:expr, $m:expr, $alter:expr) => {{
            use ml_kem::{Decapsulate, KeyExport};

            let (seed, m, (index, xor)): ([u8; 64], [u8; 32], (Index, u8)) = ($seed, $m, $alter);
            let ours = DecapsulationKey::<$ours>::from_seed(&seed).unwrap();
            let ours_seed = ours.to_seed().unwrap();
            prop_assert_eq!(ours_seed.as_ref(), &seed[..]);
            let theirs = ml_kem::DecapsulationKey::<$theirs>::from_seed(seed.into());
            let theirs_public = theirs.encapsulation_key();
            prop_assert_eq!(ours.public_key().as_ref(), &theirs_public.to_bytes()[..]);

            let (secret, ciphertext) = encaps(ours.public_key(), &m);
            let (theirs_ciphertext, theirs_secret) =
                theirs_public.encapsulate_deterministic(&m.into());
            prop_assert_eq!(ciphertext.as_ref(), &theirs_ciphertext[..]);
            prop_assert_eq!(&secret[..], &theirs_secret[..]);

            // Each decapsulates it to that secret, and an altered one to
            // the same implicit rejection.
            let ours_decapsulated = decapsulate(&ours, ciphertext.as_ref()).unwrap();
            prop_assert_eq!(&ours_decapsulated[..], &secret[..]);
            let theirs_decapsulated = theirs.decapsulate(ciphertext.as_ref().try_into().unwrap());
            prop_assert_eq!(&theirs_decapsulated[..], &secret[..]);

            let mut altered = ciphertext.as_ref().to_vec();
            let index = index.index(altered.len());
            altered[index] ^= xor;
            let ours_rejected = decapsulate(&ours, &altered).unwrap();
            let theirs_rejected = theirs.decapsulate(altered.as_slice().try_into().unwrap());
            prop_assert_eq!(&ours_rejected[..], &theirs_rejected[..]);
            prop_assert_ne!(ours_rejected, secret);

            // The key reloaded from its expanded form does the same.
            let expanded =
                DecapsulationKey::<$ours>::new(ct::into_public(ours.to_bytes()).as_ref()).unwrap();
            prop_assert_eq!(
                &decapsulate(&expanded, ciphertext.as_ref()).unwrap()[..],
                &theirs_decapsulated[..]
            );
            prop_assert_eq!(
                &decapsulate(&expanded, &altered).unwrap()[..],
                &theirs_rejected[..]
            );
        }};
    }

    // Each case generates a key, which is slow under emulation.
    proptest! {
        #![proptest_config(ProptestConfig::with_cases(32))]

        #[test]
        fn matches_rustcrypto_512(seed in any::<[u8; 64]>(), m in any::<[u8; 32]>(), alter in (any::<Index>(), 1..=255u8)) {
            matches_rustcrypto!(MlKem512, ml_kem::MlKem512, seed, m, alter);
        }

        #[test]
        fn matches_rustcrypto_768(seed in any::<[u8; 64]>(), m in any::<[u8; 32]>(), alter in (any::<Index>(), 1..=255u8)) {
            matches_rustcrypto!(MlKem768, ml_kem::MlKem768, seed, m, alter);
        }

        #[test]
        fn matches_rustcrypto_1024(seed in any::<[u8; 64]>(), m in any::<[u8; 32]>(), alter in (any::<Index>(), 1..=255u8)) {
            matches_rustcrypto!(MlKem1024, ml_kem::MlKem1024, seed, m, alter);
        }

        #[test]
        fn loaded_from_theirs_512(_case in any::<u8>()) {
            loaded_from_theirs::<MlKem512>()?;
        }

        #[test]
        fn loaded_from_theirs_768(_case in any::<u8>()) {
            loaded_from_theirs::<MlKem768>()?;
        }

        #[test]
        fn loaded_from_theirs_1024(_case in any::<u8>()) {
            loaded_from_theirs::<MlKem1024>()?;
        }

        #[test]
        fn encapsulated_by_theirs_512(alter in prop::option::of((any::<Index>(), 1..=255u8))) {
            encapsulated_by_theirs::<MlKem512>(alter)?;
        }

        #[test]
        fn encapsulated_by_theirs_768(alter in prop::option::of((any::<Index>(), 1..=255u8))) {
            encapsulated_by_theirs::<MlKem768>(alter)?;
        }

        #[test]
        fn encapsulated_by_theirs_1024(alter in prop::option::of((any::<Index>(), 1..=255u8))) {
            encapsulated_by_theirs::<MlKem1024>(alter)?;
        }
    }
}
/// Reads a CCTV file of `name = hex` lines, each blank-line-separated record
/// as its values in order.
#[cfg(not(target_os = "none"))]
fn cctv_records(name: &str) -> Vec<Vec<(String, Vec<u8>)>> {
    let text = std::io::read_to_string(cctv(name)).unwrap();
    let records: Vec<_> = text
        .split("\n\n")
        .map(|record| {
            record
                .lines()
                .map(|line| {
                    let (name, value) = line.split_once(" = ").expect("expected `name = value`");
                    (name.to_string(), hex::decode(value).unwrap_or_default())
                })
                .collect::<Vec<_>>()
        })
        .filter(|record| !record.is_empty())
        .collect();
    assert!(!records.is_empty(), "{name} has no records");
    records
}

/// The first value named `name` in a CCTV record.
#[cfg(not(target_os = "none"))]
fn cctv_value<'a>(record: &'a [(String, Vec<u8>)], name: &str) -> &'a [u8] {
    &record
        .iter()
        .find(|(n, _)| n == name)
        .unwrap_or_else(|| panic!("record lacks {name}"))
        .1
}

// A caller generic over the algorithm may rely on the auto traits of every key,
// ciphertext, and secret. Compiling it is the test.
#[test]
fn generic_auto_traits() {
    use std::panic::{RefUnwindSafe, UnwindSafe};

    fn all<T: Send + Sync + Unpin + UnwindSafe + RefUnwindSafe + 'static>() {}
    fn every<A: Algorithm>() {
        all::<DecapsulationKey<A>>();
        all::<EncapsulationKey<A>>();
        all::<Seed<A>>();
        all::<Ciphertext<A>>();
        all::<SharedSecret<A>>();
    }
    fn expanded<A: MlKem>() {
        every::<A>();
        all::<DecapsulationKeyBytes<A>>();
    }
    // The concrete markers are unwind-safe too, independently of the
    // explicit wrapper impls checked by `every` for generic callers.
    all::<XWing>();
    each_set!(all);
    every::<XWing>();
    each_set!(expanded);
}
