// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! The harnesses `admin/ct-binsec` checks under BINSEC: each runs one
//! primitive's secret paths through the public API in a single checked
//! region. A key is secret from where rind marks it, once parsed, and a
//! harness marks the other secrets it passes, such as a plaintext. A
//! harness ignores what a declassified check returns, since BINSEC takes
//! both of its values.

use core::hint::black_box;

use crate::low::ct;
use crate::low::ct_binsec::{checked, length};

/// `N` bytes of `fill`, marked secret.
fn secret<const N: usize>(fill: u8) -> [u8; N] {
    let mut bytes = [fill; N];
    ct::secret_slice(&mut bytes);
    bytes
}

// Messages take a whole block, then a partial one, through each cipher's
// tail handling. ChaCha20's take every length up to that; BINSEC cannot
// explore each length of the others in a scheduled run's time, where it reaches
// software AES, `malloc`, or a hash's buffering.
const MESSAGE: usize = 75;

/// Associated data in one part, which the one-shot kernels take.
const AAD: &[&[u8]] = &[&[4; 21]];

/// The same length in two parts, which take separate passes over the cipher
/// and its hash. The split falls inside a block, so the hash buffers.
const AAD_PARTS: &[&[u8]] = &[&[4; 5], &[4; 16]];

/// Seals and opens a message of `len` bytes.
fn seal_and_open<A: crate::aead::Algorithm>(key: &crate::aead::Key<A>, aad: &[&[u8]], len: usize) {
    let nonce = crate::aead::Nonce::assume_unique_for_key([2; 12]);
    let mut msg = secret::<MESSAGE>(3);
    let msg = &mut msg[..len];
    let tag = key.seal_in_place_separate_tag(nonce, aad, msg).unwrap();
    black_box(
        key.open_in_place_separate_tag(&[2; 12], aad, tag, msg)
            .is_ok(),
    );
}

fn aes_gcm(aad: &[&[u8]]) {
    use crate::aead::*;

    seal_and_open(&Key::<Aes128Gcm>::new(&secret(1)), aad, MESSAGE);
    seal_and_open(&Key::<Aes192Gcm>::new(&secret(1)), aad, MESSAGE);
    seal_and_open(&Key::<Aes256Gcm>::new(&secret(1)), aad, MESSAGE);
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_aes_gcm() {
    checked(|| aes_gcm(AAD));
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_aes_gcm_aad_parts() {
    checked(|| aes_gcm(AAD_PARTS));
}

// GCM hashes an IV of another length under the key, so the counter the
// cipher starts from is secret.
#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_aes_gcm_any_iv() {
    use crate::aead::{Aes256Gcm, gcm};

    checked(|| {
        let key = gcm::Key::<Aes256Gcm>::new(&secret(1), gcm::TagLength::Truncated96);
        for aad in [AAD, AAD_PARTS] {
            let iv = gcm::Iv::assume_unique_for_key(&[2; 17]).unwrap();
            let mut msg = secret::<MESSAGE>(3);
            let tag = key.seal_in_place_separate_tag(iv, aad, &mut msg).unwrap();
            black_box(
                key.open_in_place_separate_tag(&[2; 17], aad, tag.as_ref(), &mut msg)
                    .is_ok(),
            );
        }
    });
}

fn chacha20_poly1305(aad: &[&[u8]], len: usize) {
    let key = crate::aead::Key::<crate::aead::ChaCha20Poly1305>::new(&secret(1));
    seal_and_open(&key, aad, len);
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_chacha20_poly1305() {
    checked(|| chacha20_poly1305(AAD, length(MESSAGE)));
}

// Only a partial block, only whole ones, and both: each way the separate
// passes end a message. BINSEC cannot explore every length through the
// buffer the last one takes in a scheduled run's time.
#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_chacha20_poly1305_aad_parts() {
    checked(|| {
        for len in [MESSAGE - 64, 64, MESSAGE] {
            chacha20_poly1305(AAD_PARTS, len);
        }
    });
}

// On x86_64 each update hands its whole blocks to verified-garbage's AVX2
// Poly1305 (BINSEC denies IFMA); on aarch64 the scalar code takes them. The
// second's last byte stays buffered until finish pads the ciphertext.
#[cfg(any(rind_backend = "x86_64", rind_backend = "aarch64"))]
#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_chacha20_poly1305_sealer() {
    use crate::aead::*;

    checked(|| {
        let key = Key::<ChaCha20Poly1305>::new(&secret(1));
        let nonce = Nonce::assume_unique_for_key([2; 12]);
        let mut sealer = Sealer::new(&key, nonce, &[&[4; 21]]).unwrap();
        sealer.update(&mut secret::<1024>(3)).unwrap();
        sealer.update(&mut secret::<1089>(5)).unwrap();
        black_box(sealer.finish().as_ref());
    });
}

// AES-GCM sealing in pieces that end within a block, which the one-shot
// functions never buffer.
#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_aes_gcm_sealer() {
    use crate::aead::*;

    fn seal<A: Algorithm>(key: &A::KeyBytes) {
        let key = Key::<A>::new(key);
        let nonce = Nonce::assume_unique_for_key([2; 12]);
        let mut sealer = Sealer::new(&key, nonce, AAD_PARTS).unwrap();
        sealer.update(&mut secret::<MESSAGE>(3)).unwrap();
        sealer.update(&mut secret::<MESSAGE>(5)).unwrap();
        black_box(sealer.finish().as_ref());
    }
    checked(|| {
        seal::<Aes128Gcm>(&secret(1));
        seal::<Aes192Gcm>(&secret(1));
        seal::<Aes256Gcm>(&secret(1));
    });
}

// The Rust around pyca/verified-garbage's SVE2 seal and open, each stubbed
// by its contract (`proofs/Rind/Aarch64/VgChaCha20Poly1305Ct.lean`), at
// every message length up to its bound. The AAD's length stays fixed: the
// Rust only passes it through, and a symbolic one would multiply the paths.
#[cfg(rind_backend = "aarch64")]
#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_chacha20_poly1305_vg() {
    use crate::aead::*;

    crate::low::force_vg_contracts();
    checked(|| {
        let key = Key::<ChaCha20Poly1305>::new(&secret(1));
        let nonce = secret::<12>(2);
        let unique = Nonce::assume_unique_for_key(nonce);
        let aad = &secret::<21>(4);
        let mut msg = secret::<MESSAGE>(3);
        let msg = &mut msg[..length(MESSAGE)];
        let tag = key.seal_in_place_separate_tag(unique, &[aad], msg).unwrap();
        black_box(
            key.open_in_place_separate_tag(&nonce, &[aad], tag, msg)
                .is_ok(),
        );
    });
}

fn xchacha20_poly1305(aad: &[&[u8]]) {
    let key = crate::aead::RandomizedNonceKey::new(&secret::<32>(1));
    let mut msg = secret::<MESSAGE>(3).to_vec();
    let nonce = key.seal_in_place_append_tag(aad, &mut msg).unwrap();
    black_box(key.open_in_place(nonce.as_bytes(), aad, &mut msg).is_ok());
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_xchacha20_poly1305() {
    checked(|| xchacha20_poly1305(AAD));
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_xchacha20_poly1305_aad_parts() {
    checked(|| xchacha20_poly1305(AAD_PARTS));
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_quic_header_protection() {
    use crate::aead::quic::*;
    use crate::aead::{Aes128Gcm, Aes256Gcm, ChaCha20Poly1305};

    checked(|| {
        black_box(HeaderProtectionKey::<Aes128Gcm>::new(&secret(1)).mask(&[2; SAMPLE_LEN]));
        black_box(HeaderProtectionKey::<Aes256Gcm>::new(&secret(1)).mask(&[2; SAMPLE_LEN]));
        black_box(HeaderProtectionKey::<ChaCha20Poly1305>::new(&secret(1)).mask(&[2; SAMPLE_LEN]));
    });
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_aes() {
    use crate::cipher::*;

    checked(|| {
        fn one<A: Algorithm>(key: &A::KeyBytes) {
            Aes::<A>::new(key).encrypt_block(&mut secret(2));
            AesCtr::<A>::new(key)
                .apply_keystream(
                    CtrNonce::assume_unique_for_key([3; 16]),
                    &mut secret::<MESSAGE>(4),
                )
                .unwrap();
            // The cursor leaves part of a block, drains it, then runs on.
            let ctr = AesCtr::<A>::new(key);
            let mut stream = ctr.stream(CtrNonce::assume_unique_for_key([3; 16]));
            for part in secret::<MESSAGE>(4).chunks_mut(21) {
                stream.apply_keystream(part).unwrap();
            }
        }
        one::<Aes128>(&secret::<16>(1));
        one::<Aes192>(&secret::<24>(1));
        one::<Aes256>(&secret::<32>(1));
    });
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_aes_cbc() {
    use crate::cipher::*;

    checked(|| {
        fn one<A: Algorithm>(key: &A::KeyBytes) {
            let mut msg = secret::<MESSAGE>(2).to_vec();
            let iv = CbcIv::assume_unpredictable([3; 16]);
            let encrypting = AesCbcEncryptingKey::<A>::new(key);
            encrypting.encrypt(iv, &mut msg).unwrap();
            let decrypting = AesCbcDecryptingKey::<A>::new(key);
            black_box(decrypting.decrypt(&[3; 16], &mut msg).is_ok());
        }
        one::<Aes128>(&secret::<16>(1));
        one::<Aes192>(&secret::<24>(1));
        one::<Aes256>(&secret::<32>(1));
    });
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_chacha20() {
    use crate::cipher::*;

    checked(|| {
        // Eight blocks through verified-garbage's routines and a tail,
        // then every shorter length, each of which takes its own path.
        let key = ChaCha20::new(&secret(1));
        key.apply_keystream(
            ChaChaNonce::assume_unique_for_key([2; 12], 3),
            &mut secret::<{ 512 + MESSAGE }>(4),
        )
        .unwrap();
        let mut msg = secret::<MESSAGE>(4);
        key.apply_keystream(
            ChaChaNonce::assume_unique_for_key([2; 12], 3),
            &mut msg[..length(MESSAGE)],
        )
        .unwrap();
        // The cursor leaves part of a block, drains it, then runs on.
        let mut stream = key.stream(ChaChaNonce::assume_unique_for_key([2; 12], 3));
        for part in secret::<{ 3 * MESSAGE }>(4).chunks_mut(70) {
            stream.apply_keystream(part).unwrap();
        }
    });
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_aes_kw() {
    use crate::key_wrap::*;

    checked(|| {
        fn one<A: crate::cipher::Algorithm>(key_bytes: &A::KeyBytes)
        where
            A::KeyBytes: Copy,
        {
            let kek = AesKek::<A, Kw>::new(key_bytes);
            let (mut wrapped, mut unwrapped) = ([0; 24], [0; 16]);
            kek.wrap_key(&secret::<16>(2), &mut wrapped).unwrap();
            black_box(kek.unwrap_key(&wrapped, &mut unwrapped).is_ok());
            // The key buffer is 8 bytes shorter than the wrapped key, as
            // unwrapping requires, so the unwrap runs rather than refusing
            // the length.
            let (mut wrapped, mut unwrapped) = ([0; 32], [0; 24]);
            let key_copy = *key_bytes;
            let kek = AesKek::<A, Kwp>::new(&key_copy);
            kek.wrap_key(&secret::<20>(2), &mut wrapped).unwrap();
            black_box(kek.unwrap_key(&wrapped, &mut unwrapped).is_ok());
        }
        one::<Aes128>(&secret::<16>(1));
        one::<Aes192>(&secret::<24>(1));
        one::<Aes256>(&secret::<32>(1));
    });
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_digest() {
    use crate::digest::*;

    checked(|| {
        fn run<H: Algorithm>() {
            let message = secret::<150>(1);
            let _one_shot = black_box(digest::<H>(&message));
            let mut ctx = Context::<H>::new();
            ctx.update(&message[..75]);
            let _prefix = black_box(ctx.fork_finish());
            ctx.update(&message[75..]);
            let _full = black_box(ctx.finish_reset());
            let _empty = black_box(ctx.finish());
        }
        run::<legacy::Md5>();
        run::<legacy::Sha1>();
        run::<Sha256>();
        run::<Sha384>();
        run::<Sha512>();
        run::<Sha512_256>();
        run::<Sha3_256>();
        run::<Sha3_384>();
        run::<Sha3_512>();
    });
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_hmac() {
    use crate::hmac::*;

    checked(|| {
        for algorithm in [&legacy::HMAC_SHA1, &HMAC_SHA256, &HMAC_SHA384, &HMAC_SHA512] {
            let key = Key::new(algorithm, &secret::<200>(1));
            let tag = sign(&key, &secret::<150>(2));
            black_box(verify(&key, &secret::<150>(2), tag.as_ref()).is_ok());
        }
    });
}

// The generator the tests draw from, and the one signing draws its nonces
// from.
#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_hmac_drbg() {
    use crate::high::hash::{Hash, Sha256, Sha384, Sha512};
    use crate::high::hmac_drbg::{HmacDrbg, Rfc6979};
    use crate::mid::rng::RandomSource;

    fn draw<H: Hash>() {
        let mut drbg = HmacDrbg::<H>::new(&secret::<32>(1), &[2; 16], b"");
        drbg.reseed(&secret::<32>(3), b"");
        let mut out = [0; 100];
        drbg.generate(&mut out, b"additional");
        black_box(&out);

        // The second draw runs the update the first put off.
        let mut nonces = Rfc6979::<H>::new(&secret::<48>(4), &[5; 48], b"");
        let mut out = [0; 48];
        nonces.fill(&mut out).unwrap();
        nonces.fill(&mut out).unwrap();
        black_box(&out);
    }
    checked(|| {
        draw::<Sha256>();
        draw::<Sha384>();
        draw::<Sha512>();
    });
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_hkdf() {
    use crate::hkdf::*;

    checked(|| {
        let prk = Salt::new(&HKDF_SHA256, &[1; 32]).extract(&secret::<32>(2));
        let mut okm = [0; 80];
        prk.fill(&[b"info"], &mut okm).unwrap();
        Prk::new(&HKDF_SHA256, &secret::<32>(3))
            .fill(&[b"info"], &mut okm)
            .unwrap();
    });
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_pbkdf2() {
    use crate::pbkdf2::*;

    checked(|| {
        let secret = Secret::new(&PBKDF2_HMAC_SHA256, &secret::<20>(1));
        let mut out = [0; 40];
        let iterations = core::num::NonZeroU32::new(2).unwrap();
        secret.derive(iterations, &[2; 16], &mut out).unwrap();
        black_box(secret.verify(iterations, &[2; 16], &out).is_ok());
    });
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_x25519() {
    use crate::agreement::*;

    let peer = PrivateKey::from_scalar(&X25519, &[7; 32]).unwrap();
    let peer = peer.public_key().as_ref().to_vec();
    checked(|| {
        let key = PrivateKey::from_scalar(&X25519, &[1; 32]).unwrap();
        black_box(key.agree(&peer).is_ok());
    });
}

fn ecdh(algorithm: &'static crate::agreement::Algorithm, len: usize) {
    use crate::agreement::*;

    // Each scalar is below its curve's order, P-521's having a top byte of 1.
    let mut scalar = vec![1; len];
    scalar[len - 1] = 2;
    let peer = PrivateKey::from_scalar(algorithm, &scalar).unwrap();
    let peer = peer.public_key().as_ref().to_vec();
    checked(|| {
        let key = PrivateKey::from_scalar(algorithm, &vec![1; len]).unwrap();
        black_box(key.agree(&peer).is_ok());
    });
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_ecdh_p256() {
    ecdh(&crate::agreement::ECDH_P256, 32);
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_ecdh_p384() {
    ecdh(&crate::agreement::ECDH_P384, 48);
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_ecdh_p521() {
    ecdh(&crate::agreement::ECDH_P521, 66);
}

fn mlkem<P: crate::mid::mlkem::Operations>() {
    use crate::mid::mlkem::{DecapKey, Message};

    // A fixed message, so every run explores the same ciphertext: BINSEC's
    // term building stalls on a few, for as long as it is given, and a random
    // one made that a flaky check. Which ones stall moves with the compiled
    // code, so a change that stalls this one picks another.
    // See UPSTREAM.md, "BINSEC stalls on some ML-KEM ciphertexts".
    let (_, ciphertext) = DecapKey::<P>::keygen_internal(&[1; 64])
        .1
        .encaps_internal(Message([0x01; 32]));
    checked(|| {
        let (dk, ek) = DecapKey::<P>::keygen_internal(&[1; 64]);
        dk.decaps(&ek, &ciphertext)
    });
}

// X-Wing's own Rust around ML-KEM-768 and X25519: a key from its seed, a
// shared secret from fixed coins, as `mlkem` fixes its message, and its
// decapsulation.
#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_xwing() {
    use crate::mid::xwing::DecapKey;

    let ciphertext = DecapKey::from_seed(&[1; 32]).1.encaps_internal(&[1; 64]).1;
    checked(|| {
        let (dk, ek) = DecapKey::from_seed(&secret(1));
        black_box(ek.encaps_internal(&secret(1)));
        black_box(dk.decaps(&ek, &ciphertext));
    });
}

// ML-KEM-512 samples its key's noise with `eta1 = 3`, and ML-KEM-1024
// compresses its re-encryption to 11 and 5 bits.
#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_mlkem512() {
    mlkem::<crate::mid::mlkem::MlKem512>();
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_mlkem768() {
    mlkem::<crate::mid::mlkem::MlKem768>();
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_mlkem1024() {
    mlkem::<crate::mid::mlkem::MlKem1024>();
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_ed25519() {
    use crate::ed25519::*;

    checked(|| {
        let key = KeyPair::from_seed(&[1; 32]);
        let signature = key.sign(&secret::<40>(2));
        black_box(signature.as_ref());
    });
}

// Each key signs into both encodings: the fixed one, and ASN.1's DER, whose
// length depends on `r` and `s`, so it must encode them only once they are
// public.
fn ecdsa(algorithms: [&'static crate::ecdsa::SigningAlgorithm; 2], pkcs8: &[u8]) {
    use crate::ecdsa::*;

    checked(|| {
        for algorithm in algorithms {
            let key = KeyPair::from_pkcs8(algorithm, pkcs8).unwrap();
            black_box(key.sign(&secret::<40>(1)).is_ok());
        }
    });
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_ecdsa_p256() {
    use crate::ecdsa::sign::*;
    ecdsa(
        [&P256_SHA256_FIXED, &P256_SHA256_ASN1],
        include_bytes!("../high/ecdsa/secp256r1.pkcs8.der"),
    );
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_ecdsa_p384() {
    use crate::ecdsa::sign::*;
    ecdsa(
        [&P384_SHA384_FIXED, &P384_SHA384_ASN1],
        include_bytes!("../high/ecdsa/secp384r1.pkcs8.der"),
    );
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_ecdsa_p521() {
    use crate::ecdsa::sign::*;
    ecdsa(
        [&P521_SHA512_FIXED, &P521_SHA512_ASN1],
        include_bytes!("../high/ecdsa/secp521r1.pkcs8.der"),
    );
}

// The Montgomery products RSA-4096's private operation runs at its CRT
// width, 32 words: s2n-bignum's Karatsuba routines and `bn_mul4x_mont` and
// `bn_sqr8x_mont` on x86_64. BINSEC cannot finish the
// exponentiation that runs thousands of them, whose other code
// `ct_binsec_rsa2048_sign` checks at 16 words.
#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_mont_mul() {
    use crate::low::{mont_mul, mont_sqr};

    checked(|| {
        let (mut x, mut y, mut z) = ([1u64; 32], [2u64; 32], [0u64; 32]);
        // CRT's modulus is a private prime, and its `-m^-1 mod 2^64` with
        // it; the concrete values are an odd modulus and its 1.
        let mut m = [u64::MAX; 32];
        ct::secret_slice(&mut x);
        ct::secret_slice(&mut y);
        ct::secret_slice(&mut m);
        let n0 = ct::into_secret(1u64);
        mont_mul(&mut z, &x, &y, &m, n0);
        mont_sqr(&mut y, &z, &m, n0);
        black_box(&y);
    });
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_constant_time_verify() {
    black_box(checked(|| {
        crate::constant_time::verify(&secret::<33>(1), &secret::<33>(2)).is_ok()
    }));
}

// RSA's whole private operation, from loading the key, whose check reduces
// the private exponent, through the CRT exponentiations and recombination to
// the padding. RSA-2048's 16-word primes take x86_64's Karatsuba products
// and AVX2 gather, and RSA-3072's 24 its `bn_power5`.
fn rsa_sign(pkcs8: &[u8], algorithm: &'static crate::rsa::SigningAlgorithm) {
    use crate::rsa::*;

    checked(|| {
        let key = KeyPair::from_pkcs8(pkcs8).unwrap();
        black_box(key.sign(algorithm, &[1; 40]).is_ok());
    });
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_rsa2048_sign() {
    rsa_sign(
        include_bytes!("../high/rsa/rsa2048.pkcs8.der"),
        &crate::rsa::sign::PKCS1_SHA256,
    );
}

// PSS's encoding, from its fresh salt through MGF1 to the masked block,
// on the same private operation.
#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_rsa2048_pss() {
    rsa_sign(
        include_bytes!("../high/rsa/rsa2048.pkcs8.der"),
        &crate::rsa::sign::PSS_SHA256,
    );
}

// Only x86_64 runs other code at 24 words than at 16.
#[cfg(rind_backend = "x86_64")]
#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_rsa3072_sign() {
    rsa_sign(
        include_bytes!("../high/rsa/rsa3072.pkcs8.der"),
        &crate::rsa::sign::PKCS1_SHA256,
    );
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_rsa2048_oaep() {
    use crate::rsa::*;

    let der = include_bytes!("../high/rsa/rsa2048.pkcs8.der");
    let key = DecryptingKey::from_pkcs8(&OAEP_SHA256, der).unwrap();
    let ciphertext = key
        .public_key()
        .encrypt(&[1; 40], OaepLabel::EMPTY)
        .unwrap();
    checked(|| {
        let key = DecryptingKey::from_pkcs8(&OAEP_SHA256, der).unwrap();
        black_box(key.decrypt(ciphertext.as_ref(), OaepLabel::EMPTY).is_ok());
    });
}

// A refusal: BINSEC replays the values the real run declassified, so
// `ct_binsec_rsa2048_oaep` explores only an accepted ciphertext's path.
#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_rsa2048_oaep_refused() {
    use crate::rsa::*;

    let der = include_bytes!("../high/rsa/rsa2048.pkcs8.der");
    // Below the modulus, whose top bit is set, and no encryption of a
    // message.
    let ciphertext = [1; 256];
    let decrypt = || {
        let key = DecryptingKey::from_pkcs8(&OAEP_SHA256, der).unwrap();
        key.decrypt(&ciphertext, OaepLabel::EMPTY).is_ok()
    };
    assert!(!decrypt());
    checked(|| black_box(decrypt()));
}

// Each key format, read and written. `KeyPair` picks the algorithm by the
// encoding's. A key's scalar, seed, or private integers are secret in the
// document too.
#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_key_encodings() {
    use crate::high::asn1::test::rsa_private;
    use crate::{KeyPair, agreement, ecdsa, ed25519, rsa};

    const P256: &[u8] = include_bytes!("../high/ecdsa/secp256r1.pkcs8.der");
    const P384: &[u8] = include_bytes!("../high/ecdsa/secp384r1.pkcs8.der");
    const P521: &[u8] = include_bytes!("../high/ecdsa/secp521r1.pkcs8.der");
    const ED25519: &[u8] = include_bytes!("../high/asn1/testdata/ed25519-p8v2.bin");
    const SEC1: &[u8] = include_bytes!("../high/asn1/testdata/nistp256-sec1.bin");
    const RSA: &[u8] = include_bytes!("../high/rsa/rsa2048.pkcs8.der");
    /// The PKCS#1 key `RSA` ends with.
    const PKCS1: &[u8] = include_bytes!("../high/rsa/rsa2048.der");

    /// `der`, which ends with `PKCS1`, with the key's private integers marked
    /// secret, sign bytes included.
    fn marked_rsa(der: &[u8]) -> Vec<u8> {
        let (_, [_, _, private @ ..]) = rsa_private(PKCS1).unwrap();
        let start = der.len() - PKCS1.len();
        assert_eq!(&der[start..], PKCS1);
        let mut der = der.to_vec();
        for integer in private {
            let at = start + integer.as_ptr().addr() - PKCS1.as_ptr().addr();
            ct::secret_slice(&mut der[at..at + integer.len()]);
        }
        der
    }

    /// `der` with the `len` bytes after `prefix`, its private key's OCTET
    /// STRING header, marked secret.
    fn marked(der: &[u8], prefix: &[u8], len: usize) -> Vec<u8> {
        let mut der = der.to_vec();
        let at = der.windows(prefix.len()).position(|w| w == prefix).unwrap() + prefix.len();
        ct::secret_slice(&mut der[at..at + len]);
        der
    }

    let x25519 = agreement::PrivateKey::from_scalar(&agreement::X25519, &[1; 32]).unwrap();
    let x25519 = x25519.to_pkcs8();
    checked(|| {
        for (der, prefix, len) in [
            (P256, &[0x02, 0x01, 0x01, 0x04, 32][..], 32),
            (P384, &[0x02, 0x01, 0x01, 0x04, 48], 48),
            (P521, &[0x02, 0x01, 0x01, 0x04, 66], 66),
            (ED25519, &[0x04, 34, 0x04, 32], 32),
        ] {
            black_box(&KeyPair::from_pkcs8(&marked(der, prefix, len)).unwrap());
        }
        black_box(&KeyPair::from_pkcs8(&marked_rsa(RSA)).unwrap());

        let sec1 = marked(SEC1, &[0x02, 0x01, 0x01, 0x04, 32], 32);
        let key = ecdsa::KeyPair::from_sec1(&ecdsa::sign::P256_SHA256_ASN1, &sec1).unwrap();
        black_box((key.to_pkcs8().as_ref(), key.to_sec1().as_ref()));
        let key =
            ed25519::KeyPair::from_pkcs8(&marked(ED25519, &[0x04, 34, 0x04, 32], 32)).unwrap();
        black_box((key.to_pkcs8().as_ref(), key.to_pkcs8v1().as_ref()));
        for (algorithm, der, prefix, len) in [
            (
                &agreement::ECDH_P256,
                P256,
                &[0x02, 0x01, 0x01, 0x04, 32][..],
                32,
            ),
            (
                &agreement::ECDH_P384,
                P384,
                &[0x02, 0x01, 0x01, 0x04, 48],
                48,
            ),
            (
                &agreement::ECDH_P521,
                P521,
                &[0x02, 0x01, 0x01, 0x04, 66],
                66,
            ),
            (
                &agreement::X25519,
                x25519.as_ref(),
                &[0x04, 34, 0x04, 32],
                32,
            ),
        ] {
            let der = marked(der, prefix, len);
            let key = agreement::PrivateKey::from_pkcs8(algorithm, &der).unwrap();
            black_box(key.to_pkcs8().as_ref());
        }
        let key = rsa::KeyPair::from_pkcs1(&marked_rsa(PKCS1)).unwrap();
        black_box(key.to_pkcs8().as_ref());
        #[cfg(feature = "ml-dsa")]
        {
            // Its encodings mark their seed.
            let key = crate::ml_dsa::KeyPair::<crate::ml_dsa::MlDsa44>::from_seed(&secret(1));
            black_box(&KeyPair::from_pkcs8(key.to_pkcs8().as_ref()).unwrap());
        }
    });
}

// One region per parameter set, so that each signs in a scheduled run's
// time.
#[cfg(feature = "ml-dsa")]
fn mldsa<P: crate::ml_dsa::ParameterSet>() {
    use crate::ml_dsa::*;

    checked(|| {
        let key = KeyPair::<P>::from_seed(&secret::<32>(1));
        black_box(key.sign(Context::EMPTY, &[2; 40]).is_ok());
    });
}

#[cfg(feature = "ml-dsa")]
#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_mldsa_44() {
    mldsa::<crate::ml_dsa::MlDsa44>();
}

#[cfg(feature = "ml-dsa")]
#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_mldsa_65() {
    mldsa::<crate::ml_dsa::MlDsa65>();
}

#[cfg(feature = "ml-dsa")]
#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_mldsa_87() {
    mldsa::<crate::ml_dsa::MlDsa87>();
}

// Both ends of HPKE's base mode on X25519 and P-256: encapsulation,
// decapsulation, the key schedule, a message each way, and an export. It
// seals with ChaCha20-Poly1305. HPKE runs the same code around either AEAD.
#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_hpke() {
    use crate::hpke::*;

    let suite = Suite {
        kdf: &HKDF_SHA256,
        aead: &CHACHA20_POLY1305,
    };
    // The recipient's key, which the region loads again as a secret, so that
    // it opens what was sealed to it here.
    const KEY: u8 = 1;
    let mut sent = Vec::new();
    for (kem, len) in [
        (&DHKEM_X25519_HKDF_SHA256, 32),
        (&DHKEM_P256_HKDF_SHA256, 32),
    ] {
        let key = PrivateKey::from_bytes(kem, &vec![KEY; len]).unwrap();
        let (enc, mut sender) = Sender::new(suite, key.public_key(), b"info").unwrap();
        let mut message = [3; MESSAGE].to_vec();
        sender
            .seal_in_place_append_tag(b"aad", &mut message)
            .unwrap();
        sent.push((kem, len, key.public_key().as_ref().to_vec(), enc, message));
    }
    checked(|| {
        for (kem, len, public_key, enc, message) in &sent {
            let mut out = [0; 32];
            let key = PrivateKey::from_bytes(kem, &secret::<32>(KEY)[..*len]).unwrap();
            let mut recipient = Recipient::new(suite, &key, enc, b"info").unwrap();
            black_box(
                recipient
                    .open_in_place(b"aad", &mut message.clone())
                    .is_ok(),
            );
            recipient.export(b"context", &mut out).unwrap();
            let public_key = PublicKey::new(kem, public_key).unwrap();
            let (_, mut sender) = Sender::new(suite, &public_key, b"info").unwrap();
            let mut message = secret::<MESSAGE>(3).to_vec();
            sender
                .seal_in_place_append_tag(b"aad", &mut message)
                .unwrap();
            sender.export(b"context", &mut out).unwrap();
            let (enc, mut sender) = Sender::new(suite, &public_key, b"info").unwrap();
            let mut detached = secret::<MESSAGE>(3).to_vec();
            let tag = sender
                .seal_in_place_separate_tag(b"aad", &mut detached)
                .unwrap();
            let mut recipient = Recipient::new(suite, &key, &enc, b"info").unwrap();
            black_box(
                recipient
                    .open_in_place_separate_tag(b"aad", tag, &mut detached)
                    .is_ok(),
            );
        }
    });
}

// Both NEON operations dispatch to VG at 641 bytes with SVE2 denied.
#[cfg(rind_backend = "aarch64")]
#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_chacha20_poly1305_neon() {
    use crate::aead::*;
    checked(|| {
        let key = Key::<ChaCha20Poly1305>::new(&secret(1));
        let nonce = secret::<12>(2);
        let unique = Nonce::assume_unique_for_key(nonce);
        let aad = &secret::<21>(4);
        let mut msg = secret::<641>(3);
        let tag = key
            .seal_in_place_separate_tag(unique, &[aad], &mut msg)
            .unwrap();
        black_box(
            key.open_in_place_separate_tag(&nonce, &[aad], tag, &mut msg)
                .is_ok(),
        );
    });
}

// The baseline AArch64 and ADX x86-64 wrappers take the same inputs.
#[cfg(any(rind_backend = "x86_64", rind_backend = "aarch64"))]
#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_vg_ec() {
    use crate::low::p384_vg;
    #[cfg(rind_backend = "x86_64")]
    let p256 = crate::low::p256_vg::P256::check().unwrap();
    let p384 = p384_vg::MulBase::check().unwrap();
    let verify = p384_vg::Verify::check().unwrap();
    checked(|| {
        #[cfg(rind_backend = "x86_64")]
        {
            let d = secret::<32>(1);
            black_box(p256.public_key(&d));
            black_box(p256.verify(&[2; 65], &[3; 32], &[4; 64]));
        }
        black_box(p384.public_key(&secret::<48>(1)));
        black_box(verify.ecdsa_verify(&[2; 97], &[3; 48], &[4; 96]));
    });
}

#[cfg(any(rind_backend = "x86_64", rind_backend = "aarch64"))]
#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_vg_rsa_precompute() {
    let vg = crate::low::rsa_vg::Precompute::check(2048).unwrap();
    checked(|| {
        let mut pre = [0; 64];
        black_box(vg.precompute(&mut pre, &[0xff; 256]));
        pre
    });
}
