//! OpenSSL's ECDH and ECDSA on one curve, timing the same steps as the other
//! libraries' rows: key generation and encoding for ECDH, and parsing the
//! public key for each verification, while reusing fetched OpenSSL 3 handles
//! and contexts across calls.

use std::ffi::CStr;
use std::hint::black_box;

use openssl::bn::BigNum;
use openssl::ecdsa::EcdsaSig;
use openssl::pkey::{PKey, Private};

use super::ossl_evp;

pub struct Curve {
    keygen: ossl_evp::Keygen,
    pub_parser: ossl_evp::PublicParser,
    verify_ctx: ossl_evp::ReusableVerifyCtx,
    digest_name: &'static CStr,
}

impl Curve {
    /// The curve `group_name`, signing and verifying over `digest_name`.
    pub fn new(group_name: &'static CStr, digest_name: &'static CStr) -> Self {
        Self {
            keygen: ossl_evp::Keygen::new_ec(group_name),
            pub_parser: ossl_evp::PublicParser::ec(group_name),
            verify_ctx: ossl_evp::ReusableVerifyCtx::new(Some(digest_name)),
            digest_name,
        }
    }

    pub fn generate(&mut self) -> PKey<Private> {
        self.keygen.generate()
    }

    /// Generates an ephemeral key and exports its uncompressed SEC 1 public
    /// point into a stack buffer.
    #[allow(dead_code)]
    pub fn keygen_public<const PUB: usize>(&mut self) -> [u8; PUB] {
        let key = self.keygen.generate();
        ossl_evp::ec_public_key::<PUB, _>(&key)
    }

    /// An ephemeral key agreement with the uncompressed point `peer`.
    pub fn ecdh<const PUB: usize, const SEC: usize>(&mut self, peer: &[u8]) {
        let key = self.keygen.generate();
        black_box(ossl_evp::ec_public_key::<PUB, _>(&key));

        let peer = self.pub_parser.parse(peer);
        let secret = ossl_evp::agree::<SEC>(&key, &peer);
        black_box(secret);
    }

    /// Checks that an OpenSSL ephemeral key and `rind`'s `alg` agree on the
    /// same shared secret.
    pub fn verify_ecdh_against_rind<const PUB: usize, const SEC: usize>(
        &mut self,
        alg: &'static rind::agreement::Algorithm,
    ) {
        let ossl_key = self.keygen.generate();
        let ossl_pub = ossl_evp::ec_public_key::<PUB, _>(&ossl_key);
        let rind_key = rind::agreement::PrivateKey::generate(alg).unwrap();
        let peer = self.pub_parser.parse(rind_key.public_key().as_ref());
        let secret = ossl_evp::agree::<SEC>(&ossl_key, &peer);
        assert_eq!(
            secret,
            *rind_key
                .agree(&rind::agreement::PublicKey::new(alg, &ossl_pub).unwrap())
                .unwrap()
                .as_ref()
        );
    }

    /// `signature`, fixed-length `r || s`, in the DER form OpenSSL takes.
    pub fn der(signature: &[u8]) -> Vec<u8> {
        let (r, s) = signature.split_at(signature.len() / 2);
        EcdsaSig::from_private_components(
            BigNum::from_slice(r).unwrap(),
            BigNum::from_slice(s).unwrap(),
        )
        .unwrap()
        .to_der()
        .unwrap()
    }

    /// Verifies the DER `signature` with the uncompressed point `public_key`.
    pub fn verify(&mut self, public_key: &[u8], message: &[u8], signature: &[u8]) {
        let key = self.pub_parser.parse(public_key);
        self.verify_ctx.verify(&key, message, signature);
    }

    /// Checks that `verify` accepts `(public_key, signature)` on two calls and
    /// rejects the same signature under a different newly parsed key, proving
    /// `verify_ctx` binds each call's key rather than reusing the first.
    pub fn verify_checked(&mut self, public_key: &[u8], message: &[u8], signature: &[u8]) {
        self.verify(public_key, message, signature);
        let other = self.keygen.generate();
        assert!(!self.verify_ctx.try_verify(&other, message, signature));
        self.verify(public_key, message, signature);
    }

    /// Creates a reusable ECDSA signer and checks two consecutive signatures
    /// against `rind`'s verifier `alg`.
    pub fn signer<const PUB: usize, const MAX_SIG: usize>(
        &mut self,
        alg: &'static rind::ecdsa::VerificationAlgorithm,
        message: &[u8],
    ) -> ossl_evp::DigestSigner<Private> {
        let key = self.generate();
        let pub_bytes = ossl_evp::ec_public_key::<PUB, _>(&key);
        let mut signer = ossl_evp::DigestSigner::new(key, Some(self.digest_name));
        let verifier = rind::ecdsa::PublicKey::new(alg, &pub_bytes).unwrap();
        let mut sig = [0u8; MAX_SIG];
        for _ in 0..2 {
            let len = signer.sign_into(message, &mut sig);
            verifier.verify(message, &sig[..len]).unwrap();
        }
        signer
    }
}
