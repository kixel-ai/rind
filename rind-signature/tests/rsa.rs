//! RSA verification against the `rsa` crate: signatures `rsa` makes, in both
//! schemes, verifying under rind's key, signatures rind makes verifying under
//! both, and everything altered refused by both. There is no signing key on
//! this line (see the README).

use rsa::pkcs8::DecodePrivateKey;
use signature::{SignatureEncoding, Signer, Verifier};

const KEY: &[u8] = include_bytes!("data/rsa2048.pkcs8.der");

struct Xorshift(u64);

impl Xorshift {
    fn vec(&mut self, len: usize) -> Vec<u8> {
        (0..len)
            .map(|_| {
                self.0 ^= self.0 << 13;
                self.0 ^= self.0 >> 7;
                self.0 ^= self.0 << 17;
                (self.0 >> 24) as u8
            })
            .collect()
    }
}

fn private_key() -> rsa::RsaPrivateKey {
    rsa::RsaPrivateKey::from_pkcs8_der(KEY).expect("the test key parses")
}

const LENGTHS: &[usize] = &[0, 1, 31, 32, 33, 64, 100, 1000, 10_007];

macro_rules! pkcs1v15_tests {
    ($($test:ident: $ours:ident, $theirs:ty, $rind:ident;)*) => {$(
        #[test]
        fn $test() {
            use rind_signature::rsa::pkcs1v15 as rind;
            let mut rng = Xorshift(0x9e37_79b9_7f4a_7c15);
            let key = private_key();
            let public = rsa::RsaPublicKey::from(&key);
            let theirs = rsa::pkcs1v15::SigningKey::<$theirs>::new(key);
            let our_verifier = rind::VerifyingKey::<rind_digest::sha2::$ours>::try_new(public.clone()).unwrap();
            let their_verifier = rsa::pkcs1v15::VerifyingKey::<$theirs>::new(public);
            // rind's own signer, which makes the same bytes (the scheme is deterministic).
            let direct = ::rind::rsa::KeyPair::from_pkcs8(KEY).unwrap();
            for &len in LENGTHS {
                let msg = rng.vec(len);
                let theirs_sig = theirs.try_sign(&msg).unwrap();
                our_verifier.verify(&msg, &theirs_sig).unwrap();
                let ours_sig = direct.sign(&::rind::rsa::sign::$rind, &msg).unwrap();
                assert_eq!(ours_sig.as_ref(), theirs_sig.to_bytes().as_ref(), "{len} bytes");
                let ours_sig = rsa::pkcs1v15::Signature::try_from(ours_sig.as_ref()).unwrap();
                our_verifier.verify(&msg, &ours_sig).unwrap();
                their_verifier.verify(&msg, &ours_sig).unwrap();
            }
            // Altered signatures and messages, refused by both.
            let msg = rng.vec(100);
            let sig = theirs.try_sign(&msg).unwrap();
            let bytes = sig.to_bytes();
            for at in (0..bytes.len()).step_by(7) {
                let mut bad = bytes.to_vec();
                bad[at] ^= 0x01;
                let bad = rsa::pkcs1v15::Signature::try_from(bad.as_slice()).unwrap();
                assert!(our_verifier.verify(&msg, &bad).is_err(), "byte {at}");
                assert!(their_verifier.verify(&msg, &bad).is_err(), "byte {at}");
            }
            let mut other = msg.clone();
            other[0] ^= 1;
            assert!(our_verifier.verify(&other, &sig).is_err());
            assert!(their_verifier.verify(&other, &sig).is_err());
            // A signature of the wrong length.
            for len in [0usize, 1, 255, 257, 512] {
                if let Ok(short) = rsa::pkcs1v15::Signature::try_from(vec![1u8; len].as_slice()) {
                    assert!(our_verifier.verify(&msg, &short).is_err(), "{len}");
                    // `rsa` 0.9 panics on the empty signature; rind refuses it.
                    if len > 0 {
                        assert!(their_verifier.verify(&msg, &short).is_err(), "{len}");
                    }
                }
            }
            // Another hash is another signature.
            let wrong_hash = rind::VerifyingKey::<rind_digest::sha2::Sha512>::try_new(rsa::RsaPublicKey::from(&private_key())).unwrap();
            if stringify!($ours) != "Sha512" {
                assert!(wrong_hash.verify(&msg, &sig).is_err());
            }
        }
    )*};
}

pkcs1v15_tests! {
    pkcs1v15_sha256: Sha256, sha2::Sha256, PKCS1_SHA256;
    pkcs1v15_sha384: Sha384, sha2::Sha384, PKCS1_SHA384;
    pkcs1v15_sha512: Sha512, sha2::Sha512, PKCS1_SHA512;
}

macro_rules! pss_tests {
    ($($test:ident: $ours:ident, $theirs:ty;)*) => {$(
        #[test]
        fn $test() {
            use rind_signature::rsa::pss as rind;
            let mut rng = Xorshift(0xd1b5_4a32_d192_ed03);
            let key = private_key();
            let public = rsa::RsaPublicKey::from(&key);
            let theirs = rsa::pss::SigningKey::<$theirs>::new(key);
            let ours = rind::VerifyingKey::<rind_digest::sha2::$ours>::try_new(public.clone()).unwrap();
            let any_salt = rind::VerifyingKey::<rind_digest::sha2::$ours>::try_new_with_auto_salt_len(public).unwrap();
            for &len in LENGTHS {
                let msg = rng.vec(len);
                let sig = theirs.try_sign(&msg).unwrap();
                ours.verify(&msg, &sig).unwrap();
                any_salt.verify(&msg, &sig).unwrap();
                // Altered, refused.
                let mut other = msg.clone();
                other.push(0);
                assert!(ours.verify(&other, &sig).is_err());
                let bytes = sig.to_bytes();
                for at in (0..bytes.len()).step_by(11) {
                    let mut bad = bytes.to_vec();
                    bad[at] ^= 0x01;
                    let bad = rsa::pss::Signature::try_from(bad.as_slice()).unwrap();
                    assert!(ours.verify(&msg, &bad).is_err(), "byte {at}");
                }
            }
            // The empty signature `rsa` cannot encode is refused, not a panic.
            let empty = rsa::pss::Signature::try_from(&[][..]).unwrap();
            assert!(ours.verify(b"", &empty).is_err());
        }
    )*};
}

pss_tests! {
    pss_sha256: Sha256, sha2::Sha256;
    pss_sha384: Sha384, sha2::Sha384;
    pss_sha512: Sha512, sha2::Sha512;
}

/// A salt of another length than the hash's, such as RFC 9474's zero-byte
/// one: a key naming that length takes `rsa`'s signature, a key naming another
/// refuses it, and the auto-length key takes it.
#[test]
fn pss_explicit_salt_lengths() {
    use rind_signature::rsa::pss as rind;
    type Ours = rind_digest::sha2::Sha384;
    type Theirs = sha2::Sha384;
    let key = private_key();
    let public = rsa::RsaPublicKey::from(&key);
    let msg = b"explicit salt";
    for salt_len in [0usize, 20, 100] {
        let theirs_sig = rsa::pss::SigningKey::<Theirs>::new_with_salt_len(key.clone(), salt_len)
            .try_sign(msg)
            .unwrap();
        let verifier =
            rind::VerifyingKey::<Ours>::try_new_with_salt_len(public.clone(), salt_len).unwrap();
        assert_eq!(verifier.salt_len(), Some(salt_len));
        verifier.verify(msg, &theirs_sig).unwrap();
        rind::VerifyingKey::<Ours>::try_new_with_auto_salt_len(public.clone())
            .unwrap()
            .verify(msg, &theirs_sig)
            .unwrap();
        // The hash's length, 48, is none of these, so the default key refuses.
        let default = rind::VerifyingKey::<Ours>::try_new(public.clone()).unwrap();
        assert_eq!(default.salt_len(), Some(48));
        assert!(default.verify(msg, &theirs_sig).is_err(), "{salt_len}");
    }
    // rind's own PSS signature, of the same salt length, verifies too.
    let direct = ::rind::rsa::KeyPair::from_pkcs8(KEY).unwrap();
    let signature = direct
        .sign(
            &::rind::rsa::SigningAlgorithm::pss_sha384(::rind::rsa::PssSaltLength::Custom(20)),
            msg,
        )
        .unwrap();
    let signature = rsa::pss::Signature::try_from(signature.as_ref()).unwrap();
    rind::VerifyingKey::<Ours>::try_new_with_salt_len(public.clone(), 20)
        .unwrap()
        .verify(msg, &signature)
        .unwrap();
    let too_long = usize::from(u16::MAX) + 1;
    assert!(rind::VerifyingKey::<Ours>::try_new_with_salt_len(public, too_long).is_err());
}

// One generic function per trait, instantiated with rind's type.
fn generic_verify<V: Verifier<rsa::pkcs1v15::Signature>>(
    verifier: &V,
    msg: &[u8],
    sig: &rsa::pkcs1v15::Signature,
) {
    verifier.verify(msg, sig).unwrap();
}

#[test]
fn a_generic_function_runs_on_rind() {
    use rind_signature::rsa::pkcs1v15 as rind;
    let key = private_key();
    let public = rsa::RsaPublicKey::from(&key);
    let sig = rsa::pkcs1v15::SigningKey::<sha2::Sha256>::new(key).sign(b"generic over Verifier");
    let ours: rind::VerifyingKey<rind_digest::sha2::Sha256> = public.try_into().unwrap();
    generic_verify(&ours, b"generic over Verifier", &sig);
    generic_verify(&ours.clone(), b"generic over Verifier", &sig);
}

/// A public key `rsa` holds but rind refuses, a modulus under 2048 or above
/// 8192 bits: a verifying key from it is an error, never a panic, in both
/// schemes and every constructor.
#[test]
fn a_public_key_rind_refuses_is_an_error() {
    use rind_signature::rsa::{pkcs1v15, pss};
    use rsa::BigUint;

    // 2^(bits - 1) + 1 is odd and `bits` long. rind's parser takes 1024 and
    // 2047 bits, for legacy algorithms, but verifies nothing under them.
    for bits in [1024u32, 2047, 9000] {
        let modulus = (BigUint::from(1u8) << (bits as usize - 1)) | BigUint::from(1u8);
        let exponent = BigUint::from(65537u32);
        let key = rsa::RsaPublicKey::new_with_max_size(modulus, exponent, 16384).unwrap();

        type Hash = rind_digest::sha2::Sha256;
        assert!(
            pkcs1v15::VerifyingKey::<Hash>::try_new(key.clone()).is_err(),
            "{bits}"
        );
        assert!(
            pkcs1v15::VerifyingKey::<Hash>::try_from(key.clone()).is_err(),
            "{bits}"
        );
        assert!(
            pss::VerifyingKey::<Hash>::try_new(key.clone()).is_err(),
            "{bits}"
        );
        assert!(
            pss::VerifyingKey::<Hash>::try_new_with_auto_salt_len(key.clone()).is_err(),
            "{bits}"
        );
        assert!(
            pss::VerifyingKey::<Hash>::try_new_with_salt_len(key.clone(), 0).is_err(),
            "{bits}"
        );
        assert!(pss::VerifyingKey::<Hash>::try_from(key).is_err(), "{bits}");
    }
}
