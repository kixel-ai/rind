//! The operations `admin/timing dudect` tests: each one whose secret rind's
//! API can set, on the paths that run 512-bit VAES or AVX-512 IFMA on a CPU
//! that has them. A build with `--cfg rind_portable` runs the same operations
//! on the portable backend.
//!
//! The fixed class holds one random secret, the random class a new one per
//! value. Every other input is the same for both, but for what the secret
//! itself determines: a key's public half, and a ciphertext to open. Each
//! input, with its key, is built outside the timed call.
//!
//! On a mobile Zen 5 (family 1Ah model 24h), rind's dispatch takes these to:
//!
//! - AES-GCM, 1347 bytes: BoringSSL's `aes_gcm_{enc,dec}_update_vaes_avx512`.
//! - AES-GCM, 9216 bytes: `vg_aes_gcm_seal_contiguous_prepared_vaes_vpclmul_avx512`
//!   and `vg_aes_gcm_open_prepared_vaes_vpclmul_avx512`.
//! - ChaCha20-Poly1305: `vg_chacha20_poly1305_open_ifma`.
//! - X25519: `vg_x25519_exchange_ifma`.
//! - Ed25519: `vg_ed25519_sign_expanded_avx2_ifma`.
//! - RSA-2048: `vg_rsa_private_crt_precomputed_ifma`, the form for one
//!   512-bit multiplier.
//! - ML-KEM-768: `vg_mlkem768_decaps_avx512`.
//!
//! Left out are key generation and encapsulation, whose secrets come from the
//! system, and RSA-OAEP decryption, which `admin/timing marvin` times.

use rind::kem::{self, MlKem768};
use rind::{aead, agreement, ed25519, rsa};

use crate::dudect::{Classes, Config, Run, classes, run};

pub struct Case {
    pub name: String,
    pub run: Box<dyn Fn(&Config) -> Run>,
}

fn case(name: impl Into<String>, run: impl Fn(&Config) -> Run + 'static) -> Case {
    Case {
        name: name.into(),
        run: Box::new(run),
    }
}

/// Values in each class.
const VALUES: usize = 64;
/// RSA keys in each class, which take longer to generate.
const RSA_KEYS: usize = 8;
const MESSAGE: &[u8] = b"a public message";
const AAD: &[u8] = b"public associated data";

/// The planted leak, which must be found, then every case.
pub fn all() -> Vec<Case> {
    let mut cases = vec![case("planted/early-exit-compare", |config| {
        let expected = random::<32>();
        // The fixed value differs from the expected one only in its last
        // byte, the random ones almost always in their first.
        let mut last = expected;
        last[31] ^= 1;
        let values = classes(VALUES, last, random::<32>);
        run(
            config,
            &values,
            |value| *value,
            |value| early_exit_eq(&expected, value),
        )
    })];

    for (name, algorithm) in [
        ("aes-128-gcm", &aead::AES_128_GCM),
        ("aes-256-gcm", &aead::AES_256_GCM),
    ] {
        // 1347 bytes leaves a partial final block, and 9216 is where VG's
        // kernel takes over (`VG_FROM` in rind/src/low/x86_64/aes_gcm.rs).
        cases.push(seal::<1347>(name, algorithm));
        cases.push(open::<1347>(name, algorithm));
        cases.push(seal::<9216>(name, algorithm));
        cases.push(open::<9216>(name, algorithm));
    }
    cases.push(open::<1347>("chacha20-poly1305", &aead::CHACHA20_POLY1305));

    cases.push(case("x25519/agree", |config| {
        let generate = || agreement::PrivateKey::generate(&agreement::X25519).unwrap();
        let peer = generate().public_key().clone();
        run(
            config,
            &secrets(32),
            |scalar| agreement::PrivateKey::from_scalar(&agreement::X25519, scalar).unwrap(),
            |key| key.agree(peer.as_ref()).unwrap(),
        )
    }));

    cases.push(case("ed25519/sign", |config| {
        run(
            config,
            &secrets(32),
            |seed| ed25519::KeyPair::from_seed(seed).unwrap(),
            |key| key.sign(MESSAGE),
        )
    }));

    cases.push(case("rsa-2048/sign", |config| {
        let generate = || {
            let key = rsa::KeyPair::generate(rsa::KeySize::Rsa2048).unwrap();
            key.to_pkcs8().as_ref().to_vec()
        };
        run(
            config,
            &classes(RSA_KEYS, generate(), generate),
            |der| rsa::KeyPair::from_pkcs8(der).unwrap(),
            |key| key.sign(&rsa::sign::PKCS1_SHA256, MESSAGE).unwrap(),
        )
    }));

    // The implicit rejection branch: the fixed ciphertext is valid, and the
    // random ones are it with a byte changed.
    cases.push(case("ml-kem-768/decapsulate-ciphertext", |config| {
        let key = kem::DecapsulationKey::<MlKem768>::generate().unwrap();
        let (valid, secret) = key.public_key().encapsulate().unwrap();
        assert!(key.decapsulate(&valid).as_ref() == secret.as_ref());
        let ciphertexts = classes(VALUES, valid.as_ref().to_vec(), || {
            let tampered = tamper(valid.as_ref());
            let parsed = kem::Ciphertext::new(&tampered).unwrap();
            assert!(key.decapsulate(&parsed).as_ref() != secret.as_ref());
            tampered
        });
        run(
            config,
            &ciphertexts,
            |ciphertext| kem::Ciphertext::<MlKem768>::new(ciphertext).unwrap(),
            |ciphertext| key.decapsulate(ciphertext),
        )
    }));

    // The rejection secret `z`, which only an invalid ciphertext uses. `d`,
    // and so the public key, is the same in every key.
    cases.push(case("ml-kem-768/decapsulate-z", |config| {
        let d = random::<32>();
        let key = |z: &Vec<u8>| {
            kem::DecapsulationKey::<MlKem768>::from_seed(&[&d[..], z].concat()).unwrap()
        };
        let public = key(&vec![0; 32]).public_key().clone();
        let (valid, secret) = public.encapsulate().unwrap();
        let invalid = kem::Ciphertext::new(&tamper(valid.as_ref())).unwrap();
        assert!(key(&vec![0; 32]).decapsulate(&invalid).as_ref() != secret.as_ref());
        run(config, &secrets(32), key, |key| key.decapsulate(&invalid))
    }));
    cases
}

/// Sealing one `N`-byte plaintext, under the key as the secret.
fn seal<const N: usize>(name: &str, algorithm: &'static aead::Algorithm) -> Case {
    case(format!("{name}/seal-{N}"), move |config| {
        let plaintext = random::<N>();
        run(
            config,
            &secrets(algorithm.key_len()),
            |secret| {
                let key = aead::Key::new(algorithm, secret).unwrap();
                // Makes what a key keeps from its first long message, such as
                // VG's context, before the timed one.
                let mut buf = plaintext;
                key.seal_in_place_separate_tag(nonce(), AAD, &mut buf)
                    .unwrap();
                key
            },
            |key| {
                let mut buf = plaintext;
                key.seal_in_place_separate_tag(nonce(), AAD, &mut buf)
                    .unwrap()
            },
        )
    })
}

/// Opening the sealing of one `N`-byte plaintext, under the key as the
/// secret.
fn open<const N: usize>(name: &str, algorithm: &'static aead::Algorithm) -> Case {
    case(format!("{name}/open-{N}"), move |config| {
        let plaintext = random::<N>();
        run(
            config,
            &secrets(algorithm.key_len()),
            |secret| {
                let key = aead::Key::new(algorithm, secret).unwrap();
                let mut ciphertext = plaintext.to_vec();
                let tag = key
                    .seal_in_place_separate_tag(nonce(), AAD, &mut ciphertext)
                    .unwrap();
                (key, ciphertext, tag)
            },
            |(key, ciphertext, tag)| {
                let mut buf = [0; N];
                buf.copy_from_slice(ciphertext);
                key.open_in_place_separate_tag(nonce(), AAD, *tag, &mut buf)
                    .unwrap()[0]
            },
        )
    })
}

fn nonce() -> aead::Nonce {
    aead::Nonce::assume_unique_for_key([7; 12])
}

/// `ciphertext` with one byte changed.
fn tamper(ciphertext: &[u8]) -> Vec<u8> {
    let mut ciphertext = ciphertext.to_vec();
    let [at, flip] = random::<2>();
    let at = usize::from(at) * ciphertext.len() / 256;
    ciphertext[at] ^= flip | 1;
    ciphertext
}

fn random<const N: usize>() -> [u8; N] {
    let mut bytes = [0; N];
    rind::rand::fill(&mut bytes).unwrap();
    bytes
}

/// Secret byte strings of `len`.
fn secrets(len: usize) -> Classes<Vec<u8>> {
    let random = || random::<32>()[..len].to_vec();
    classes(VALUES, random(), random)
}

/// A comparison that stops at the first difference, which the harness must
/// find.
#[inline(never)]
fn early_exit_eq(a: &[u8; 32], b: &[u8; 32]) -> bool {
    // `black_box` keeps the compiler from turning the loop into `bcmp`,
    // whose wide loads compare 32 bytes without exiting early.
    a.iter().zip(b).all(|(x, y)| std::hint::black_box(*x) == *y)
}

#[cfg(test)]
mod tests {
    use super::*;

    // No workflow runs the command, so this keeps its cases working: every
    // one runs end to end, on too few measurements to say anything.
    #[test]
    fn every_case_runs() {
        let config = Config {
            seconds: 0.0,
            enough: 20,
            ticks_per_second: 1,
        };
        for case in all() {
            let run = (case.run)(&config);
            assert!(run.test.measurements > config.enough, "{}", case.name);
        }
    }
}
