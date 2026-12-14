// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use num_bigint::{BigInt, BigUint};

use super::*;

struct Vector {
    secret: Vec<u8>,
    public: Vec<u8>,
    message: Vec<u8>,
    signature: Vec<u8>,
}

/// RFC 8032 section 7.4's Ed448 vectors, but the one with a context.
fn rfc8032() -> Vec<Vector> {
    let path = format!(
        "{}/../thirdparty/vectors/rfc8032/rfc8032.txt",
        env!("CARGO_MANIFEST_DIR")
    );
    let text = std::fs::read_to_string(&path).unwrap_or_else(|_| panic!("cannot open {path}"));
    // The table of contents names both sections first, without a newline.
    let text = &text[text.find("7.4.  Test Vectors for Ed448\n").unwrap()..];
    let text = &text[..text.find("7.5.  Test Vectors for Ed448ph\n").unwrap()];
    let mut vectors = vec![];
    for block in text.split("-----").skip(1) {
        let mut fields: Vec<(&str, Vec<u8>)> = vec![];
        for line in block.lines().map(str::trim) {
            if line.ends_with(':') {
                fields.push((line, vec![]));
            } else if let Some((label, value)) = fields.last_mut()
                && *label != "ALGORITHM:"
                && !line.is_empty()
                && line.bytes().all(|b| b.is_ascii_hexdigit())
            {
                value.extend(hex::decode(line).unwrap());
            }
        }
        let field = |prefix: &str| {
            fields
                .iter()
                .find(|(label, _)| label.starts_with(prefix))
                .map(|(label, value)| (*label, value.clone()))
        };
        if field("CONTEXT").is_some() {
            continue;
        }
        let Some((_, signature)) = field("SIGNATURE") else {
            continue;
        };
        let (label, message) = field("MESSAGE").unwrap();
        let len: usize = label
            .split(' ')
            .nth(2)
            .and_then(|len| len.parse().ok())
            .unwrap();
        assert_eq!(message.len(), len, "{label}");
        vectors.push(Vector {
            secret: field("SECRET KEY").unwrap().1,
            public: field("PUBLIC KEY").unwrap().1,
            message,
            signature,
        });
    }
    vectors
}

/// Under `admin/ctgrind`, the seed is secret, so this checks key generation
/// and signing branch on and index by nothing secret.
#[test]
fn rfc8032_vectors() {
    let vectors = rfc8032();
    assert_eq!(vectors.len(), 8);
    for vector in vectors {
        let key = SigningKey::from_seed(&vector.secret.try_into().unwrap());
        assert_eq!(key.verifying_key().bytes()[..], vector.public[..]);
        let signature = key.sign(&vector.message);
        assert_eq!(signature[..], vector.signature[..]);
        let public = VerifyingKey::from_bytes(&vector.public).unwrap();
        public.verify(&signature, &vector.message).unwrap();
        assert_eq!(
            public.verify(&signature, b"another message"),
            Err(Error::BadSignature)
        );
    }
}

fn big(limbs: &[u32]) -> BigUint {
    BigUint::from_slice(limbs)
}

#[test]
fn constants() {
    let one = BigUint::from(1u32);
    assert_eq!(big(&L) + big(&C), &one << 446);
    // [L]B is the identity, and [L - 1]B is -B.
    let base = Point::base();
    let identity = Point::IDENTITY.encode();
    assert_eq!(base.mul(&Scalar(L)).encode(), identity);
    let mut l_minus_one = L;
    l_minus_one[0] -= 1;
    assert_eq!(base.mul(&Scalar(l_minus_one)).encode(), base.neg().encode());
    let zero = Scalar([0; 14]);
    assert_eq!(base.mul(&zero).encode(), identity);
    assert_eq!(
        Point::mul_add_vartime(&zero, &base, &zero, &base).encode(),
        identity
    );
}

/// A few limbs from a 64-bit xorshift.
fn pseudo_random<const N: usize>(state: &mut u64) -> [u32; N] {
    core::array::from_fn(|_| {
        *state ^= *state << 13;
        *state ^= *state >> 7;
        *state ^= *state << 17;
        *state as u32
    })
}

#[test]
fn scalars_match_integers() {
    let l = big(&L);
    let mut l_limbs = [0; 29];
    l_limbs[..14].copy_from_slice(&L);
    let mut two_l = [0; 29];
    let digits = (&l << 1u32).to_u32_digits();
    two_l[..digits.len()].copy_from_slice(&digits);
    let mut state = 0x0123_4567_89ab_cdef;
    let mut wide = vec![[0; 29], [u32::MAX; 29], l_limbs, two_l];
    wide.extend((0..64).map(|_| pseudo_random::<29>(&mut state)));
    for x in wide {
        assert_eq!(big(&Scalar::reduce(&x).0), big(&x) % &l, "{x:x?}");
    }

    let mut max = L;
    max[0] -= 1;
    let mut scalars = vec![Scalar([0; 14]), Scalar(max)];
    scalars.extend((0..8).map(|_| Scalar::reduce(&pseudo_random::<14>(&mut state))));
    for k in &scalars {
        for s in &scalars {
            let r = &scalars[1];
            let expected = (big(&k.0) * big(&s.0) + big(&r.0)) % &l;
            assert_eq!(big(&Scalar::mul_add(k, s, r).0), expected);
        }
        // The digits sum back to the scalar.
        let sum = k
            .signed_radix16()
            .iter()
            .rev()
            .fold(BigInt::ZERO, |acc, &d| acc * 16 + i32::from(d));
        assert_eq!(sum, BigInt::from(big(&k.0)));
        assert!(
            k.signed_radix16()[..112]
                .iter()
                .all(|d| (-8..8).contains(d))
        );
    }
}

/// The encoding a public key decodes from, or why it is refused.
fn public_key(bytes: &[u8]) -> Result<[u8; 57], Error> {
    VerifyingKey::from_bytes(bytes).map(|key| *key.bytes())
}

#[test]
fn refuses_bad_public_keys() {
    use KeyFormatError::{NotOnCurve, SmallOrder};

    let y = |low: u8, sign: u8| {
        let mut bytes = [0u8; 57];
        bytes[0] = low;
        bytes[56] = sign;
        bytes
    };
    // p is 2^448 - 2^224 - 1, so p - 1 ends ..fe and p ..ff at byte 0.
    let mut p = [0xff; 57];
    p[28] = 0xfe;
    p[56] = 0;
    let mut minus_one = p;
    minus_one[0] = 0xfe;
    // p + 1 is 2^448 - 2^224.
    let mut p_plus_one = [0; 57];
    p_plus_one[28..56].fill(0xff);
    let mut minus_one_negative = minus_one;
    minus_one_negative[56] = 0x80;
    for (bytes, error) in [
        // The identity, the point of order 2, and the two of order 4.
        (y(1, 0), SmallOrder),
        (minus_one, SmallOrder),
        (y(0, 0), SmallOrder),
        (y(0, 0x80), SmallOrder),
        // x = 0 with the sign bit set.
        (y(1, 0x80), NotOnCurve),
        (minus_one_negative, NotOnCurve),
        // y = p and p + 1, the non-canonical 0 and 1.
        (p, NotOnCurve),
        (p_plus_one, NotOnCurve),
        // A bit of the last byte's but its top.
        (y(1, 1), NotOnCurve),
        (y(1, 0x40), NotOnCurve),
    ] {
        assert_eq!(public_key(&bytes), Err(error.into()), "{bytes:x?}");
    }
    for len in [0, 56, 58] {
        assert_eq!(
            public_key(&vec![0; len]),
            Err(KeyFormatError::WrongLength.into())
        );
    }

    // A y has a point exactly when (y^2 - 1) / (d y^2 - 1) is a square.
    let one = BigUint::from(1u32);
    let prime = (&one << 448) - (&one << 224) - &one;
    let d = &prime - 39081u32;
    let (mut on, mut off) = (0, 0);
    for low in 2..40u8 {
        let y2 = BigUint::from(low) * low;
        let v: BigUint = (&d * &y2 + &prime - 1u32) % &prime;
        let ratio = (&y2 - 1u32) * v.modpow(&(&prime - 2u32), &prime) % &prime;
        let square = ratio.modpow(&((&prime - 1u32) >> 1), &prime) == one;
        assert_eq!(public_key(&y(low, 0)).is_ok(), square, "{low}");
        if square {
            on += 1;
            let negative = public_key(&y(low, 0x80)).unwrap();
            assert_eq!(negative[56], 0x80);
        } else {
            off += 1;
            assert_eq!(public_key(&y(low, 0)), Err(NotOnCurve.into()));
        }
    }
    assert!(on > 0 && off > 0);
}

#[test]
fn refuses_malformed_signatures() {
    let vector = rfc8032().remove(0);
    let public = VerifyingKey::from_bytes(&vector.public).unwrap();
    let verify = |signature: &[u8]| public.verify(signature, &vector.message);
    verify(&vector.signature).unwrap();

    // S + L, below 2^448, is the same S modulo L, but not canonical.
    let s = BigUint::from_bytes_le(&vector.signature[57..]) + big(&L);
    let s = s.to_bytes_le();
    let mut malleated = vector.signature.clone();
    malleated[57..].fill(0);
    malleated[57..57 + s.len()].copy_from_slice(&s);
    assert_eq!(verify(&malleated), Err(Error::BadSignature));

    // S = L, and S with its last byte set.
    let mut at_l = vector.signature.clone();
    at_l[57..].copy_from_slice(&Scalar(L).to_bytes());
    assert_eq!(verify(&at_l), Err(Error::BadSignature));
    let mut high = vector.signature.clone();
    high[113] = 1;
    assert_eq!(verify(&high), Err(Error::BadSignature));

    for len in [0, 113, 115] {
        let mut signature = vector.signature.clone();
        signature.resize(len, 0);
        assert_eq!(verify(&signature), Err(Error::BadSignature));
    }
}
