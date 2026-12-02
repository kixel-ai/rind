//! ECDSA on each curve against RustCrypto's own: the same public key for the
//! same scalar, each verifying the other's signatures in both encodings, the
//! same key from a compressed or compact point, and the malformed scalars,
//! points, and signatures both refuse.

use signature::{Signer, Verifier};

/// Runs `body` on the curves whose `ecdsa` module offers DER signatures through
/// `Signer` and `Verifier`, which P-521's does not.
macro_rules! der {
    (full, $body:block) => {
        $body
    };
    (bare, $body:block) => {};
}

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

/// `n + delta` for a small `delta`, big-endian.
fn add_small(n: &[u8], delta: i8) -> Vec<u8> {
    let mut v = n.to_vec();
    let mut carry = delta as i16;
    for byte in v.iter_mut().rev() {
        let sum = *byte as i16 + carry;
        *byte = sum.rem_euclid(256) as u8;
        carry = sum.div_euclid(256);
        if carry == 0 {
            break;
        }
    }
    v
}

const LENGTHS: &[usize] = &[0, 1, 31, 32, 33, 63, 64, 65, 127, 128, 129, 1000, 10_007];

macro_rules! curve_tests {
    ($mod:ident, $ours:ident, $theirs:ident, $curve:ident, $len:expr, $der:ident) => {
        mod $mod {
            use ::$theirs::ecdsa as rc;
            use rind_signature::$ours::ecdsa as rind;

            use super::*;

            const SCALAR_LEN: usize = $len;

            fn scalar(rng: &mut Xorshift) -> Vec<u8> {
                // A scalar well below the order: a zero top byte.
                let mut s = rng.vec(SCALAR_LEN);
                s[0] = 0;
                if s.iter().all(|b| *b == 0) {
                    s[SCALAR_LEN - 1] = 1;
                }
                s
            }

            #[test]
            fn the_same_public_key_and_signatures_that_verify_both_ways() {
                let mut rng = Xorshift(0x9e37_79b9_7f4a_7c15);
                for _ in 0..8 {
                    let secret = scalar(&mut rng);
                    let ours = rind::SigningKey::from_slice(&secret).unwrap();
                    let theirs = rc::SigningKey::from_slice(&secret).unwrap();
                    assert_eq!(
                        rind::VerifyingKey::from(&ours)
                            .to_encoded_point(false)
                            .as_bytes(),
                        rc::VerifyingKey::from(&theirs)
                            .to_encoded_point(false)
                            .as_bytes()
                    );
                    for &len in LENGTHS {
                        let msg = rng.vec(len);
                        // rind's signature, in both encodings, verifies under RustCrypto's key.
                        let fixed: rind::Signature = ours.try_sign(&msg).unwrap();
                        rc::VerifyingKey::from(&theirs)
                            .verify(&msg, &fixed)
                            .unwrap();
                        rind::VerifyingKey::from(&ours)
                            .verify(&msg, &fixed)
                            .unwrap();
                        der!($der, {
                            let der: rind::DerSignature = ours.try_sign(&msg).unwrap();
                            rc::VerifyingKey::from(&theirs)
                                .verify(&msg, &rc::Signature::from_der(der.as_bytes()).unwrap())
                                .unwrap();
                            rind::VerifyingKey::from(&ours).verify(&msg, &der).unwrap();
                        });
                        // RustCrypto's, under rind's.
                        let theirs_fixed: rc::Signature = theirs.sign(&msg);
                        rind::VerifyingKey::from(&ours)
                            .verify(&msg, &theirs_fixed)
                            .unwrap();
                        der!($der, {
                            let theirs_der: rc::DerSignature = theirs_fixed.to_der();
                            rind::VerifyingKey::from(&ours)
                                .verify(&msg, &theirs_der)
                                .unwrap();
                        });
                    }
                }
            }

            #[test]
            fn what_is_altered_is_refused_by_both() {
                let mut rng = Xorshift(0xd1b5_4a32_d192_ed03);
                let secret = scalar(&mut rng);
                let ours = rind::SigningKey::from_slice(&secret).unwrap();
                let theirs = rc::SigningKey::from_slice(&secret).unwrap();
                let msg = rng.vec(100);
                let sig: rind::Signature = ours.try_sign(&msg).unwrap();
                let bytes = sig.to_bytes();
                // Every bit of the fixed signature.
                for byte in 0..bytes.len() {
                    for bit in 0..8 {
                        let mut bad = bytes.to_vec();
                        bad[byte] ^= 1 << bit;
                        // A flip can make a scalar zero or out of range: then the
                        // signature does not even parse, which is a refusal too.
                        if let Ok(bad) = rind::Signature::from_slice(&bad) {
                            assert!(
                                rind::VerifyingKey::from(&ours).verify(&msg, &bad).is_err(),
                                "byte {byte} bit {bit}"
                            );
                            assert!(
                                rc::VerifyingKey::from(&theirs).verify(&msg, &bad).is_err(),
                                "byte {byte} bit {bit}"
                            );
                        }
                    }
                }
                // Another message, and another key.
                let mut other = msg.clone();
                other[0] ^= 1;
                assert!(
                    rind::VerifyingKey::from(&ours)
                        .verify(&other, &sig)
                        .is_err()
                );
                assert!(
                    rc::VerifyingKey::from(&theirs)
                        .verify(&other, &sig)
                        .is_err()
                );
                let stranger = rind::SigningKey::from_slice(&scalar(&mut rng)).unwrap();
                assert!(
                    rind::VerifyingKey::from(&stranger)
                        .verify(&msg, &sig)
                        .is_err()
                );
                der!($der, {
                    // A DER signature with its bytes altered or cut.
                    let der: rind::DerSignature = ours.try_sign(&msg).unwrap();
                    let der_bytes = der.as_bytes().to_vec();
                    for at in 0..der_bytes.len() {
                        let mut bad = der_bytes.clone();
                        bad[at] ^= 0x01;
                        if let Ok(bad) = rind::DerSignature::from_bytes(&bad) {
                            assert!(
                                rind::VerifyingKey::from(&ours).verify(&msg, &bad).is_err(),
                                "der byte {at}"
                            );
                            assert!(
                                rc::Signature::from_der(bad.as_bytes()).is_ok_and(|bad| {
                                    rc::VerifyingKey::from(&theirs).verify(&msg, &bad).is_ok()
                                }) == false,
                                "der byte {at}"
                            );
                        }
                    }
                    for cut in [0, 1, 2, der_bytes.len() - 1] {
                        assert!(rind::DerSignature::from_bytes(&der_bytes[..cut]).is_err());
                    }
                });
            }

            #[test]
            fn malformed_scalars_are_refused_by_both() {
                use ::$theirs::elliptic_curve::Curve;
                // The order's `Uint` is padded to whole limbs (72 bytes for P-521).
                let wide = {
                    use ::$theirs::elliptic_curve::bigint::ArrayEncoding;
                    <::$theirs::$curve as Curve>::ORDER.to_be_byte_array()
                };
                let (pad, order) = wide.as_slice().split_at(wide.len() - SCALAR_LEN);
                assert!(pad.iter().all(|b| *b == 0));
                let order = order.to_vec();
                for (what, bad) in [
                    ("zero", vec![0u8; SCALAR_LEN]),
                    ("n", order.clone()),
                    ("n + 1", add_small(&order, 1)),
                    ("all ones", vec![0xff; SCALAR_LEN]),
                ] {
                    assert!(rind::SigningKey::from_slice(&bad).is_err(), "{what}: ours");
                    assert!(rc::SigningKey::from_slice(&bad).is_err(), "{what}: theirs");
                }
                // n - 1 is the largest valid scalar, for both.
                let largest = add_small(&order, -1);
                let ours = rind::SigningKey::from_slice(&largest).unwrap();
                let theirs = rc::SigningKey::from_slice(&largest).unwrap();
                assert_eq!(
                    rind::VerifyingKey::from(&ours)
                        .to_encoded_point(false)
                        .as_bytes(),
                    rc::VerifyingKey::from(&theirs)
                        .to_encoded_point(false)
                        .as_bytes()
                );
                // A scalar longer than the field, or empty.
                for len in [0usize, SCALAR_LEN + 1, 2 * SCALAR_LEN] {
                    assert!(
                        rind::SigningKey::from_slice(&vec![1u8; len]).is_err(),
                        "{len}"
                    );
                }
                // Both left-pad a shorter scalar from 24 bytes, and refuse 23.
                assert!(rind::SigningKey::from_slice(&[1u8; 23]).is_err());
                assert!(rc::SigningKey::from_slice(&[1u8; 23]).is_err());
                for len in [24, SCALAR_LEN - 1] {
                    let short = vec![0x5au8; len];
                    let ours = rind::SigningKey::from_slice(&short).unwrap();
                    let theirs = rc::SigningKey::from_slice(&short).unwrap();
                    assert_eq!(
                        ours.to_bytes().as_slice(),
                        theirs.to_bytes().as_slice(),
                        "{len}"
                    );
                    assert_eq!(
                        rind::VerifyingKey::from(&ours)
                            .to_encoded_point(false)
                            .as_bytes(),
                        rc::VerifyingKey::from(&theirs)
                            .to_encoded_point(false)
                            .as_bytes(),
                        "{len}"
                    );
                }
            }

            #[test]
            fn malformed_points_are_refused_by_both() {
                let mut rng = Xorshift(0x1234_5678);
                let key = rind::SigningKey::from_slice(&scalar(&mut rng)).unwrap();
                let point = rind::VerifyingKey::from(&key)
                    .to_encoded_point(false)
                    .as_bytes()
                    .to_vec();
                assert!(rind::VerifyingKey::from_sec1_bytes(&point).is_ok());
                assert!(rc::VerifyingKey::from_sec1_bytes(&point).is_ok());
                // Off the curve (y changed), a bad tag, the point at infinity, truncated.
                let mut off_curve = point.clone();
                *off_curve.last_mut().unwrap() ^= 1;
                let mut bad_tag = point.clone();
                bad_tag[0] = 0x05;
                for (what, bad) in [
                    ("off the curve", off_curve),
                    ("bad tag", bad_tag),
                    ("infinity", vec![0u8]),
                    ("empty", vec![]),
                    ("truncated", point[..point.len() - 1].to_vec()),
                    ("extended", [point.as_slice(), &[0]].concat()),
                ] {
                    assert!(
                        rind::VerifyingKey::from_sec1_bytes(&bad).is_err(),
                        "{what}: ours"
                    );
                    assert!(
                        rc::VerifyingKey::from_sec1_bytes(&bad).is_err(),
                        "{what}: theirs"
                    );
                }
            }

            /// A compressed SEC1 point loads as RustCrypto's `from_sec1_bytes`
            /// loads it: the same key as its uncompressed form, verifying
            /// RustCrypto's signatures; the other parity is another key, and an
            /// x at or above the field's prime is refused by both.
            #[test]
            fn compressed_points_load_as_rustcrypto_does() {
                let mut rng = Xorshift(0x0bad_cafe);
                for _ in 0..8 {
                    let secret = scalar(&mut rng);
                    let theirs = rc::SigningKey::from_slice(&secret).unwrap();
                    let compressed = rc::VerifyingKey::from(&theirs).to_encoded_point(true);
                    let compressed = compressed.as_bytes();
                    let uncompressed = rc::VerifyingKey::from(&theirs).to_encoded_point(false);
                    assert_eq!(compressed.len(), 1 + SCALAR_LEN);
                    let ours = rind::VerifyingKey::from_sec1_bytes(compressed).unwrap();
                    assert_eq!(
                        ours.to_encoded_point(false).as_bytes(),
                        uncompressed.as_bytes()
                    );
                    assert_eq!(
                        ours,
                        rind::VerifyingKey::from_sec1_bytes(uncompressed.as_bytes()).unwrap()
                    );
                    let msg = rng.vec(100);
                    let fixed: rc::Signature = theirs.sign(&msg);
                    ours.verify(&msg, &fixed).unwrap();
                    der!($der, {
                        let der: rc::DerSignature = fixed.to_der();
                        ours.verify(&msg, &der).unwrap();
                    });

                    // The other parity is the negated point: a valid key for
                    // both, which the signature does not verify under.
                    let mut flipped = compressed.to_vec();
                    flipped[0] ^= 1;
                    let other = rind::VerifyingKey::from_sec1_bytes(&flipped).unwrap();
                    assert!(rc::VerifyingKey::from_sec1_bytes(&flipped).is_ok());
                    assert_ne!(other, ours);
                    assert!(other.verify(&msg, &fixed).is_err());
                }
                // x = 2^(8 * len) - 1 is at or above every curve's prime.
                let mut too_big = vec![0xffu8; 1 + SCALAR_LEN];
                too_big[0] = 0x02;
                assert!(rind::VerifyingKey::from_sec1_bytes(&too_big).is_err());
                assert!(rc::VerifyingKey::from_sec1_bytes(&too_big).is_err());
            }

            /// A compact SEC1 point, `0x05 || x`, loads as RustCrypto's
            /// `from_sec1_bytes` loads it: the point at x with the smaller y,
            /// which over these keys is sometimes the key's own point and
            /// sometimes its negation.
            #[test]
            fn compact_points_load_as_rustcrypto_does() {
                let mut rng = Xorshift(0x0c0f_fee5);
                for _ in 0..16 {
                    let theirs = rc::SigningKey::from_slice(&scalar(&mut rng)).unwrap();
                    let uncompressed = rc::VerifyingKey::from(&theirs).to_encoded_point(false);
                    let x = &uncompressed.as_bytes()[1..1 + SCALAR_LEN];
                    let compact = [&[0x05], x].concat();
                    let expected = rc::VerifyingKey::from_sec1_bytes(&compact).unwrap();
                    let ours = rind::VerifyingKey::from_sec1_bytes(&compact).unwrap();
                    assert_eq!(
                        ours.to_encoded_point(false).as_bytes(),
                        expected.to_encoded_point(false).as_bytes()
                    );
                }
                let mut too_big = vec![0xffu8; 1 + SCALAR_LEN];
                too_big[0] = 0x05;
                assert!(rind::VerifyingKey::from_sec1_bytes(&too_big).is_err());
                assert!(rc::VerifyingKey::from_sec1_bytes(&too_big).is_err());
            }

            #[test]
            fn a_generic_function_runs_on_rind() {
                fn sign_verify<K, S>(key: &K, verifying: &impl Verifier<S>, msg: &[u8])
                where
                    K: Signer<S>,
                {
                    let signature = key.sign(msg);
                    verifying.verify(msg, &signature).unwrap();
                }
                let mut secret = vec![0x11; SCALAR_LEN];
                secret[0] = 0;
                let key = rind::SigningKey::from_slice(&secret).unwrap();
                let public = rind::VerifyingKey::from(&key);
                sign_verify::<_, rind::Signature>(&key, &public, b"generic over Signer");
                der!($der, {
                    sign_verify::<_, rind::DerSignature>(&key, &public, b"generic over Signer");
                });
            }
        }
    };
}

curve_tests!(p256, p256, p256, NistP256, 32, full);
curve_tests!(p384, p384, p384, NistP384, 48, full);
curve_tests!(p521, p521, p521, NistP521, 66, bare);

/// A clone is the same key: equal to the original, with the same scalar and
/// public key, and a different scalar is not equal.
#[test]
fn a_clone_is_the_same_key() {
    use rind_signature::p256::ecdsa::{SigningKey, VerifyingKey};
    let ours = SigningKey::from_slice(&[0x17; 32]).unwrap();
    let clone = ours.clone();
    assert!(clone == ours);
    assert_eq!(clone.to_bytes(), ours.to_bytes());
    assert_eq!(clone.verifying_key(), &VerifyingKey::from(&ours));
    let signature: rind_signature::p256::ecdsa::Signature = clone.sign(b"clone");
    VerifyingKey::from(&ours)
        .verify(b"clone", &signature)
        .unwrap();
    assert!(SigningKey::from_slice(&[0x18; 32]).unwrap() != ours);
}

/// `SigningKey::random`, as `p256` 0.13's example draws its key: a key RustCrypto
/// takes the same scalar of, from a generator whose first draws are refused.
macro_rules! random_tests {
    ($($test:ident: $module:ident, $theirs:ident, $len:expr;)*) => {$(
        #[test]
        fn $test() {
            use rand_core::{CryptoRng, OsRng, RngCore};
            use rind_signature::$module::ecdsa::SigningKey;

            // All-ones is above every curve's order, and all-zeros is zero: both
            // are drawn again.
            struct Refusing(u8);
            impl RngCore for Refusing {
                fn next_u32(&mut self) -> u32 {
                    unreachable!()
                }
                fn next_u64(&mut self) -> u64 {
                    unreachable!()
                }
                fn fill_bytes(&mut self, dest: &mut [u8]) {
                    self.0 += 1;
                    dest.fill(match self.0 {
                        1 => 0xff,
                        2 => 0x00,
                        _ => 0x11,
                    });
                }
                fn try_fill_bytes(&mut self, dest: &mut [u8]) -> Result<(), rand_core::Error> {
                    self.fill_bytes(dest);
                    Ok(())
                }
            }
            impl CryptoRng for Refusing {}

            let key = SigningKey::random(&mut Refusing(0));
            let mut expected = vec![0x11u8; $len];
            // P-521's scalar has 9 bits in its first two bytes.
            if $len == 66 {
                expected[0] = 0x01;
            }
            assert_eq!(key.to_bytes().as_slice(), expected.as_slice());
            let theirs = ::$theirs::ecdsa::SigningKey::from_slice(&key.to_bytes()).unwrap();
            assert_eq!(theirs.to_bytes().as_slice(), key.to_bytes().as_slice());
            assert!(SigningKey::random(&mut OsRng) != SigningKey::random(&mut OsRng));
        }
    )*};
}

random_tests! {
    random_p256: p256, p256, 32;
    random_p384: p384, p384, 48;
    random_p521: p521, p521, 66;
}
