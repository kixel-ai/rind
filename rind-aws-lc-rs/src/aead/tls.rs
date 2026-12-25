//! AES-GCM keys for TLS records, which refuse a nonce whose sequence number
//! does not increase, as AWS-LC's TLS AEADs do.

#[cfg(feature = "alloc")]
use alloc::vec::Vec;
use core::fmt;
use core::ops::RangeFrom;

use super::{
    Aad, Algorithm, LessSafeKey, NONCE_LEN, Nonce, TAG_LEN, Tag, TlsProtocolId, UnboundKey,
};
use crate::error::Unspecified;

/// A TLS record sealing key, for AES-128-GCM or AES-256-GCM.
pub struct TlsRecordSealingKey {
    key: LessSafeKey,
    protocol: TlsProtocolId,
    min_next: u64,
    // TLS 1.3's first nonce is the IV itself, whose last 8 bytes mask every
    // later sequence number.
    mask: Option<u64>,
}

impl TlsRecordSealingKey {
    /// Expands `key_bytes` for `algorithm`, which must be [`super::AES_128_GCM`] or [`super::AES_256_GCM`].
    pub fn new(
        algorithm: &'static Algorithm,
        protocol: TlsProtocolId,
        key_bytes: &[u8],
    ) -> Result<Self, Unspecified> {
        Ok(Self {
            key: tls_key(algorithm, key_bytes)?,
            protocol,
            min_next: 0,
            mask: None,
        })
    }

    // Takes `nonce`'s sequence number, refused unless it is above the last, to
    // seal `len` and `extra_len` bytes. A message too long to seal still uses
    // it up, as in AWS-LC, which checks the length last. A seal this refuses
    // zeroes its output, as AWS-LC's does, so a caller that ignores the error
    // sends no plaintext.
    fn check(&mut self, nonce: &Nonce, len: usize, extra_len: usize) -> Result<(), Unspecified> {
        let given = u64::from_be_bytes(nonce.0[NONCE_LEN - 8..].try_into()?);
        let given = match self.protocol {
            TlsProtocolId::TLS12 => given,
            TlsProtocolId::TLS13 => given ^ *self.mask.get_or_insert(given),
        };
        match given.checked_add(1) {
            Some(next) if given >= self.min_next => self.min_next = next,
            _ => return Err(Unspecified),
        }
        match self.key.algorithm.takes_message(len, extra_len) {
            true => Ok(()),
            false => Err(Unspecified),
        }
    }

    /// Seals `in_out` in place and appends the tag to it.
    pub fn seal_in_place_append_tag<A, InOut>(
        &mut self,
        nonce: Nonce,
        aad: Aad<A>,
        in_out: &mut InOut,
    ) -> Result<(), Unspecified>
    where
        A: AsRef<[u8]>,
        InOut: AsMut<[u8]> + for<'in_out> Extend<&'in_out u8>,
    {
        // Bad buffers leave the nonce unused, as in aws-lc-rs.
        let (plaintext, tag_out) = super::append_tag_room(in_out)?;
        if let Err(refused) = self.check(&nonce, plaintext.len(), 0) {
            plaintext.fill(0);
            return Err(refused);
        }
        let tag = self.key.seal_in_place_separate_tag(nonce, aad, plaintext)?;
        tag_out.copy_from_slice(tag.as_ref());
        Ok(())
    }

    /// Seals `in_out` in place and returns the tag.
    pub fn seal_in_place_separate_tag<A>(
        &mut self,
        nonce: Nonce,
        aad: Aad<A>,
        in_out: &mut [u8],
    ) -> Result<Tag, Unspecified>
    where
        A: AsRef<[u8]>,
    {
        if let Err(refused) = self.check(&nonce, in_out.len(), 0) {
            in_out.fill(0);
            return Err(refused);
        }
        self.key.seal_in_place_separate_tag(nonce, aad, in_out)
    }

    /// As [`LessSafeKey::seal_out_of_place_scatter`].
    pub fn seal_out_of_place_scatter<A>(
        &mut self,
        nonce: Nonce,
        aad: Aad<A>,
        in_plaintext: &[u8],
        out_ciphertext: &mut [u8],
        extra_in: &[u8],
        extra_out_and_tag: &mut [u8],
    ) -> Result<(), Unspecified>
    where
        A: AsRef<[u8]>,
    {
        // Bad buffers leave the nonce unused, as in aws-lc-rs.
        super::check_scatter(in_plaintext, out_ciphertext, extra_in, extra_out_and_tag)?;
        let sealed = self
            .check(&nonce, in_plaintext.len(), extra_in.len())
            .and_then(|()| {
                self.key.seal_out_of_place_scatter(
                    nonce,
                    aad,
                    in_plaintext,
                    out_ciphertext,
                    extra_in,
                    extra_out_and_tag,
                )
            });
        // The key's own seal can still fail to allocate, with the plaintext
        // already copied out.
        if sealed.is_err() {
            out_ciphertext.fill(0);
            extra_out_and_tag.fill(0);
        }
        sealed
    }

    /// As [`LessSafeKey::seal_out_of_place_append`].
    #[cfg(feature = "alloc")]
    pub fn seal_out_of_place_append<A>(
        &mut self,
        nonce: Nonce,
        aad: Aad<A>,
        in_plaintext: &[u8],
        extra_in: &[u8],
        out: &mut Vec<u8>,
    ) -> Result<(), Unspecified>
    where
        A: AsRef<[u8]>,
    {
        let aad = Aad::from(aad.as_ref());
        // If `out` cannot grow, the nonce is left unused, as in aws-lc-rs.
        super::append_sealed(in_plaintext, extra_in, out, |in_out| {
            self.check(&nonce, in_out.len(), 0)?;
            self.key.seal_in_place_separate_tag(nonce, aad, in_out)
        })
    }

    /// The algorithm this key was made for.
    pub fn algorithm(&self) -> &'static Algorithm {
        self.key.algorithm
    }

    /// The TLS version this key checks nonces for.
    pub fn tls_protocol_id(&self) -> TlsProtocolId {
        self.protocol
    }
}

impl fmt::Debug for TlsRecordSealingKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TlsRecordSealingKey")
            .field("key", &AsUnbound(&self.key))
            .field("protocol", &self.protocol)
            .finish()
    }
}

/// A TLS record opening key, for AES-128-GCM or AES-256-GCM.
pub struct TlsRecordOpeningKey {
    key: LessSafeKey,
    protocol: TlsProtocolId,
}

impl TlsRecordOpeningKey {
    /// Expands `key_bytes` for `algorithm`, which must be [`super::AES_128_GCM`] or [`super::AES_256_GCM`].
    pub fn new(
        algorithm: &'static Algorithm,
        protocol: TlsProtocolId,
        key_bytes: &[u8],
    ) -> Result<Self, Unspecified> {
        Ok(Self {
            key: tls_key(algorithm, key_bytes)?,
            protocol,
        })
    }

    /// Opens `in_out`, the ciphertext followed by its tag, and returns the plaintext.
    pub fn open_in_place<'in_out, A>(
        &self,
        nonce: Nonce,
        aad: Aad<A>,
        in_out: &'in_out mut [u8],
    ) -> Result<&'in_out mut [u8], Unspecified>
    where
        A: AsRef<[u8]>,
    {
        self.open_within(nonce, aad, in_out, 0..)
    }

    /// Opens `in_out[ciphertext_and_tag]`, and returns the plaintext, moved to the front of `in_out`.
    pub fn open_within<'in_out, A>(
        &self,
        nonce: Nonce,
        aad: Aad<A>,
        in_out: &'in_out mut [u8],
        ciphertext_and_tag: RangeFrom<usize>,
    ) -> Result<&'in_out mut [u8], Unspecified>
    where
        A: AsRef<[u8]>,
    {
        // AWS-LC clears a ciphertext too long to open, as it does one that
        // fails to; rind leaves it.
        if let Some(tag_offset) = in_out.len().checked_sub(TAG_LEN)
            && let Some(ciphertext) = in_out.get_mut(ciphertext_and_tag.start..tag_offset)
            && !self.key.algorithm.takes_message(ciphertext.len(), 0)
        {
            ciphertext.fill(0);
            return Err(Unspecified);
        }
        self.key.open_within(nonce, aad, in_out, ciphertext_and_tag)
    }

    /// The algorithm this key was made for.
    pub fn algorithm(&self) -> &'static Algorithm {
        self.key.algorithm
    }

    /// The TLS version this key is for.
    pub fn tls_protocol_id(&self) -> TlsProtocolId {
        self.protocol
    }
}

impl fmt::Debug for TlsRecordOpeningKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TlsRecordOpeningKey")
            .field("key", &AsUnbound(&self.key))
            .field("protocol", &self.protocol)
            .finish()
    }
}

/// Shows a TLS key as aws-lc-rs's `Debug` does, which names the key it
/// holds `UnboundKey`.
struct AsUnbound<'a>(&'a LessSafeKey);

impl fmt::Debug for AsUnbound<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt_debug("UnboundKey", f)
    }
}

fn tls_key(algorithm: &'static Algorithm, key_bytes: &[u8]) -> Result<LessSafeKey, Unspecified> {
    if !algorithm.is_aes_gcm_128_or_256() {
        return Err(Unspecified);
    }
    Ok(LessSafeKey::new(UnboundKey::new(algorithm, key_bytes)?))
}

#[cfg(test)]
mod tests {
    use super::super::{AES_128_GCM, AES_256_GCM};
    use super::*;

    /// A message one byte too long is refused, and its nonce is used up, as
    /// AWS-LC's `EVP_aead_aes_*_gcm_tls1*` do.
    #[test]
    #[cfg(target_pointer_width = "64")]
    fn too_long_uses_the_nonce() {
        const MAX: usize = (1 << 36) - 32;
        // The first nonce's sequence number is 0 in TLS 1.3, whatever its bytes.
        let nonce = |sequence: u8| Nonce([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, sequence]);
        for (algorithm, key) in [(&AES_128_GCM, &[7; 16][..]), (&AES_256_GCM, &[7; 32])] {
            for protocol in [TlsProtocolId::TLS12, TlsProtocolId::TLS13] {
                for (len, extra_len) in [(MAX + 1, 0), (MAX, 1), (0, MAX + 1), (usize::MAX, 1)] {
                    let mut key = TlsRecordSealingKey::new(algorithm, protocol, key).unwrap();
                    assert!(key.check(&nonce(0), len, extra_len).is_err());
                    assert!(key.check(&nonce(0), 0, 0).is_err());
                    assert!(key.check(&nonce(1), MAX, 0).is_ok());
                    assert!(key.check(&nonce(2), len, extra_len).is_err());
                    assert!(key.check(&nonce(2), 0, 0).is_err());
                    assert!(key.check(&nonce(3), MAX - 1, 1).is_ok());
                }
            }
        }
    }
}
