use std::fmt;

use dimpl::crypto::{Buf, HashAlgorithm, HashProvider, HmacProvider, SecureRandom};
use dimpl::{CryptoError, CryptoOperation};
use rind::{digest, hmac};

#[derive(Debug)]
pub(crate) struct Hasher;

pub(crate) static HASH: Hasher = Hasher;

impl HashProvider for Hasher {
    #[expect(
        clippy::unreachable,
        reason = "dimpl asks only for a suite's hash, SHA-256 or SHA-384"
    )]
    fn create_hash(&self, algorithm: HashAlgorithm) -> Box<dyn dimpl::crypto::HashContext> {
        match algorithm {
            HashAlgorithm::SHA256 => Box::new(Running(digest::Context::<digest::Sha256>::new())),
            HashAlgorithm::SHA384 => Box::new(Running(digest::Context::<digest::Sha384>::new())),
            _ => {
                unreachable!("dimpl asks only for a suite's hash, and no suite uses {algorithm:?}")
            }
        }
    }
}

struct Running<H: digest::Algorithm>(digest::Context<H>);

impl<H: digest::Algorithm> fmt::Debug for Running<H> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Running").finish_non_exhaustive()
    }
}

impl<H: digest::Algorithm> dimpl::crypto::HashContext for Running<H> {
    fn update(&mut self, data: &[u8]) {
        self.0.update(data);
    }

    fn clone_and_finalize(&self, out: &mut Buf) {
        let digest = self.0.fork_finish();
        out.clear();
        out.extend_from_slice(digest.as_ref());
    }
}

#[derive(Debug)]
pub(crate) struct Mac;

pub(crate) static HMAC: Mac = Mac;

impl HmacProvider for Mac {
    fn hmac(
        &self,
        hash: HashAlgorithm,
        key: &[u8],
        data: &[u8],
        out: &mut [u8],
    ) -> Result<usize, CryptoError> {
        let algorithm = match hash {
            HashAlgorithm::SHA256 => &hmac::HMAC_SHA256,
            HashAlgorithm::SHA384 => &hmac::HMAC_SHA384,
            _ => return Err(CryptoError::UnsupportedHmacHash(hash)),
        };
        let tag = hmac::sign(&hmac::Key::new(algorithm, key), data);
        let tag = tag.as_ref();
        out.get_mut(..tag.len())
            .ok_or(CryptoError::OperationFailed(CryptoOperation::ComputeHmac))?
            .copy_from_slice(tag);
        Ok(tag.len())
    }
}

#[derive(Debug)]
pub(crate) struct Random;

pub(crate) static RANDOM: Random = Random;

impl SecureRandom for Random {
    fn fill(&self, buf: &mut [u8]) -> Result<(), CryptoError> {
        rind::rand::fill(buf).or(Err(CryptoError::OperationFailed(
            CryptoOperation::FillRandom,
        )))
    }
}
