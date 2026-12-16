// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Pure Ed448 signatures (RFC 8032 section 5.2, empty context).

use crate::error::{Error, KeyFormatError};
use crate::low;
use crate::low::curve448::TwistedPoint;
use crate::mid::sha3::Shake256Sponge;

/// RFC 8032 §5.2 `dom4(0, "")` prefix: `"SigEd448" || 0x00 || 0x00`.
const DOM4_PURE_EMPTY: [u8; 10] = *b"SigEd448\x00\x00";

/// Compute 114 bytes of `SHAKE256(a)`.
fn shake256_114_1(a: &[u8]) -> [u8; 114] {
    let mut sponge = Shake256Sponge::new();
    sponge.absorb(a);
    let mut out = [0u8; 114];
    sponge.finish().squeeze(&mut out);
    out
}

/// Compute 114 bytes of `SHAKE256(dom4(0, "") || a || b)`.
fn shake256_114_dom2(a: &[u8], b: &[u8]) -> [u8; 114] {
    let mut sponge = Shake256Sponge::new();
    sponge.absorb(&DOM4_PURE_EMPTY);
    sponge.absorb(a);
    sponge.absorb(b);
    let mut out = [0u8; 114];
    sponge.finish().squeeze(&mut out);
    out
}

/// Compute 114 bytes of `SHAKE256(dom4(0, "") || a || b || c)`.
fn shake256_114_dom3(a: &[u8], b: &[u8], c: &[u8]) -> [u8; 114] {
    let mut sponge = Shake256Sponge::new();
    sponge.absorb(&DOM4_PURE_EMPTY);
    sponge.absorb(a);
    sponge.absorb(b);
    sponge.absorb(c);
    let mut out = [0u8; 114];
    sponge.finish().squeeze(&mut out);
    out
}

/// Extract the clamped, reduced secret scalar `a < L` from `expanded = SHAKE256(seed, 114)`.
fn clamped_scalar_from_expanded(expanded: &[u8; 114]) -> [u8; 56] {
    let mut a = [0u8; 56];
    a.copy_from_slice(&expanded[..56]);
    // RFC 8032 §5.2.5: clear lowest 2 bits, set bit 447 (byte 55 bit 7), byte 56 is 0.
    a[0] &= 0xfc;
    a[55] |= 0x80;
    low::curve448::scalar_reduce_u448(&a)
}

/// An Ed448 signing key (57-byte seed, 114-byte SHAKE256 expansion, cached public key).
pub(crate) struct SigningKey {
    seed: [u8; 57],
    expanded: [u8; 114],
    verifying_key: VerifyingKey,
}

crate::zeroable!(SigningKey {
    seed,
    expanded,
    verifying_key
});

impl SigningKey {
    /// Derive an Ed448 signing key pair from a 57-byte seed (RFC 8032 §5.2.5).
    pub(crate) fn from_seed(seed: &[u8; 57]) -> Self {
        let seed = &low::ct::into_secret(*seed);
        let expanded = shake256_114_1(seed);
        let a = clamped_scalar_from_expanded(&expanded);

        let (pub_bytes, point) = low::ed448_base_mul_keypair(&a);
        let pub_bytes = low::ct::into_public(pub_bytes);
        let point = low::ct::into_public(point);

        Self {
            seed: *seed,
            expanded,
            verifying_key: VerifyingKey {
                bytes: pub_bytes,
                point,
            },
        }
    }

    /// Sign `msg` with Pure Ed448 (empty context, RFC 8032 §5.2.6).
    pub(crate) fn sign(&self, msg: &[u8]) -> [u8; 114] {
        let a = clamped_scalar_from_expanded(&self.expanded);
        let prefix = &self.expanded[57..114];

        // r = SHAKE256(dom4(0, "") || prefix || msg, 114) mod L
        let r_hash = shake256_114_dom2(prefix, msg);
        let r = low::curve448::scalar_reduce_wide_114(&r_hash);

        // R = [r]B (compressed 57 bytes)
        let mut sig_r = [0u8; 57];
        low::ed448_base_mul_compress(&mut sig_r, &r);
        let sig_r = low::ct::into_public(sig_r);

        // k = SHAKE256(dom4(0, "") || R || A || msg, 114) mod L
        let k_hash = shake256_114_dom3(&sig_r, &self.verifying_key.bytes, msg);
        let k = low::curve448::scalar_reduce_wide_114(&k_hash);

        // S = (r + k * a) mod L (encoded as 57 bytes with byte 56 = 0)
        let s = low::curve448::scalar_madd(&k, &a, &r);

        let mut sig = [0u8; 114];
        sig[0..57].copy_from_slice(&sig_r);
        sig[57..113].copy_from_slice(&s);
        sig[113] = 0;
        low::ct::into_public(sig)
    }

    pub(crate) fn verifying_key(&self) -> &VerifyingKey {
        &self.verifying_key
    }

    pub(crate) fn as_seed_bytes(&self) -> &[u8; 57] {
        &self.seed
    }
}

impl Drop for SigningKey {
    fn drop(&mut self) {
        low::zeroise_value(self);
    }
}

/// An Ed448 verifying key: 57-byte encoding and cached 4-isogenous twisted point.
#[derive(Clone, Debug)]
pub(crate) struct VerifyingKey {
    bytes: [u8; 57],
    point: TwistedPoint,
}

crate::zeroable!(VerifyingKey { bytes, point });

impl VerifyingKey {
    /// Parse a 57-byte Ed448 public key, rejecting non-canonical, off-curve, and
    /// small-order encodings.
    pub(crate) fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        let arr: [u8; 57] = bytes.try_into().map_err(|_| KeyFormatError::WrongLength)?;
        let point =
            low::curve448::ed448_decode_public_key(&arr).ok_or(KeyFormatError::NotOnCurve)?;
        Ok(Self { bytes: arr, point })
    }

    pub(crate) fn as_bytes(&self) -> [u8; 57] {
        self.bytes
    }

    pub(crate) fn bytes(&self) -> &[u8; 57] {
        &self.bytes
    }

    /// Verify a 114-byte Pure Ed448 signature over `message` (RFC 8032 §5.2.7).
    pub(crate) fn verify(&self, signature: &[u8; 114], message: &[u8]) -> Result<(), Error> {
        let mut r_bytes = [0u8; 57];
        let mut s_bytes = [0u8; 57];
        r_bytes.copy_from_slice(&signature[0..57]);
        s_bytes.copy_from_slice(&signature[57..114]);

        if !low::curve448::scalar_is_canonical(&s_bytes) {
            return Err(Error::BadSignature);
        }

        let mut s56 = [0u8; 56];
        s56.copy_from_slice(&s_bytes[0..56]);

        let k_hash = shake256_114_dom3(&r_bytes, &self.bytes, message);
        let k = low::curve448::scalar_reduce_wide_114(&k_hash);

        if low::ed448_verify_vartime(&self.point, &r_bytes, &s56, &k) {
            Ok(())
        } else {
            Err(Error::BadSignature)
        }
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;

    struct Rfc8032Vector {
        seed: &'static str,
        public: &'static str,
        msg: &'static str,
        sig: &'static str,
    }

    // RFC 8032 section 7.4 pure Ed448 (empty context) test vectors.
    const VECTORS: [Rfc8032Vector; 3] = [
        // Empty message
        Rfc8032Vector {
            seed: "6c82a562cb808d10d632be89c8513ebf6c929f34ddfa8c9f63c9960ef6e348a3528c8a3fcc2f044e39a3fc5b94492f8f032e7549a20098f95b",
            public: "5fd7449b59b461fd2ce787ec616ad46a1da1342485a70e1f8a0ea75d80e96778edf124769b46c7061bd6783df1e50f6cd1fa1abeafe8256180",
            msg: "",
            sig: "533a37f6bbe457251f023c0d88f976ae2dfb504a843e34d2074fd823d41a591f2b233f034f628281f2fd7a22ddd47d7828c59bd0a21bfd3980ff0d2028d4b18a9df63e006c5d1c2d345b925d8dc00b4104852db99ac5c7cdda8530a113a0f4dbb61149f05a7363268c71d95808ff2e652600",
        },
        // 1-byte message
        Rfc8032Vector {
            seed: "c4eab05d357007c632f3dbb48489924d552b08fe0c353a0d4a1f00acda2c463afbea67c5e8d2877c5e3bc397a659949ef8021e954e0a12274e",
            public: "43ba28f430cdff456ae531545f7ecd0ac834a55d9358c0372bfa0c6c6798c0866aea01eb00742802b8438ea4cb82169c235160627b4c3a9480",
            msg: "03",
            sig: "26b8f91727bd62897af15e41eb43c377efb9c610d48f2335cb0bd0087810f4352541b143c4b981b7e18f62de8ccdf633fc1bf037ab7cd779805e0dbcc0aae1cbcee1afb2e027df36bc04dcecbf154336c19f0af7e0a6472905e799f1953d2a0ff3348ab21aa4adafd1d234441cf807c03a00",
        },
        // 256-byte message
        Rfc8032Vector {
            seed: "2ec5fe3c17045abdb136a5e6a913e32ab75ae68b53d2fc149b77e504132d37569b7e766ba74a19bd6162343a21c8590aa9cebca9014c636df5",
            public: "79756f014dcfe2079f5dd9e718be4171e2ef2486a08f25186f6bff43a9936b9bfe12402b08ae65798a3d81e22e9ec80e7690862ef3d4ed3a00",
            msg: "15777532b0bdd0d1389f636c5f6b9ba734c90af572877e2d272dd078aa1e567cfa80e12928bb542330e8409f3174504107ecd5efac61ae7504dabe2a602ede89e5cca6257a7c77e27a702b3ae39fc769fc54f2395ae6a1178cab4738e543072fc1c177fe71e92e25bf03e4ecb72f47b64d0465aaea4c7fad372536c8ba516a6039c3c2a39f0e4d832be432dfa9a706a6e5c7e19f397964ca4258002f7c0541b590316dbc5622b6b2a6fe7a4abffd96105eca76ea7b98816af0748c10df048ce012d901015a51f189f3888145c03650aa23ce894c3bd889e030d565071c59f409a9981b51878fd6fc110624dcbcde0bf7a69ccce38fabdf86f3bef6044819de11",
            sig: "c650ddbb0601c19ca11439e1640dd931f43c518ea5bea70d3dcde5f4191fe53f00cf966546b72bcc7d58be2b9badef28743954e3a44a23f880e8d4f1cfce2d7a61452d26da05896f0a50da66a239a8a188b6d825b3305ad77b73fbac0836ecc60987fd08527c1a8e80d5823e65cafe2a3d00",
        },
    ];

    #[test]
    fn rfc8032_vectors() {
        // Decoding a key compares field elements inside rind-low, which checks
        // for an `Entry` even in rind's unit tests.
        let _entry = low::Entry::new_secret();
        for tv in &VECTORS {
            let seed: [u8; 57] = hex::decode(tv.seed).unwrap().try_into().unwrap();
            let pub_want: [u8; 57] = hex::decode(tv.public).unwrap().try_into().unwrap();
            let msg = hex::decode(tv.msg).unwrap();
            let sig_want: [u8; 114] = hex::decode(tv.sig).unwrap().try_into().unwrap();

            let sk = SigningKey::from_seed(&seed);
            assert_eq!(sk.verifying_key().as_bytes(), pub_want);

            let sig = sk.sign(&msg);
            assert_eq!(sig, sig_want);

            let vk = VerifyingKey::from_bytes(&pub_want).unwrap();
            assert!(vk.verify(&sig, &msg).is_ok());

            // Also cross-check portable generic verification directly
            let k_hash = shake256_114_dom3(&sig[..57], &pub_want, &msg);
            let k = low::curve448::scalar_reduce_wide_114(&k_hash);
            let mut r_bytes = [0u8; 57];
            r_bytes.copy_from_slice(&sig[..57]);
            let mut s56 = [0u8; 56];
            s56.copy_from_slice(&sig[57..113]);
            assert!(low::curve448::ed448_verify_vartime(
                &vk.point, &r_bytes, &s56, &k
            ));

            // Corrupted message, R, S must fail
            assert_eq!(vk.verify(&sig, &[0x42]), Err(Error::BadSignature));
            let mut bad_r = sig;
            bad_r[0] ^= 1;
            assert_eq!(vk.verify(&bad_r, &msg), Err(Error::BadSignature));
            let mut bad_s = sig;
            bad_s[57] ^= 1;
            assert_eq!(vk.verify(&bad_s, &msg), Err(Error::BadSignature));
            let mut bad_top = sig;
            bad_top[56] |= 1;
            assert_eq!(vk.verify(&bad_top, &msg), Err(Error::BadSignature));
            let mut bad_s_top = sig;
            bad_s_top[113] = 1;
            assert_eq!(vk.verify(&bad_s_top, &msg), Err(Error::BadSignature));
        }
    }
}
