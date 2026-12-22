// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::fmt;
use core::mem::ManuallyDrop;

use super::{AES_128_GCM, AES_192_GCM, AES_256_GCM, Inner, Nonce, single};
use crate::Error;
use crate::cipher::Algorithm;
use crate::low::{zeroable, zeroise_value};
use crate::mid::aes::check_gcm_iv;
use crate::mid::aes_gcm::AesGcm;
use crate::mid::gcm_pieces;

/// How long an AES-GCM tag is: one of NIST SP 800-38D's lengths, named in bits.
///
/// A forger's every try at a `t`-bit tag succeeds with probability 2^-t, and
/// each forgery against a short tag also helps recover the authentication key
/// (Ferguson, "Authentication weaknesses in GCM"). Keep [`TagLength::Full`]
/// unless a protocol fixes a shorter tag; SP 800-38D's Appendix C bounds how
/// much one key may open under 32- and 64-bit tags.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
#[repr(u8)]
pub enum TagLength {
    /// The whole 128-bit tag.
    Full,
    /// The first 120 bits of the tag.
    Truncated120,
    /// The first 112 bits of the tag.
    Truncated112,
    /// The first 104 bits of the tag.
    Truncated104,
    /// The first 96 bits of the tag.
    Truncated96,
    /// The first 64 bits of the tag.
    Truncated64,
    /// The first 32 bits of the tag.
    Truncated32,
}

impl TagLength {
    fn bytes(self) -> usize {
        match self {
            Self::Full => 16,
            Self::Truncated120 => 15,
            Self::Truncated112 => 14,
            Self::Truncated104 => 13,
            Self::Truncated96 => 12,
            Self::Truncated64 => 8,
            Self::Truncated32 => 4,
        }
    }
}

/// An AES-GCM IV of any length but zero, which the caller promises seals
/// only once under a key.
///
/// It is not `Clone`, so one value seals at most one message.
pub struct Iv<'a>(&'a [u8]);

impl<'a> Iv<'a> {
    /// Wraps `iv`, which the caller promises is never reused with the same
    /// key, failing with [`Error::WrongLength`] if it is empty or past GCM's
    /// limit of 2^61 - 1 bytes.
    pub fn assume_unique_for_key(iv: &'a [u8]) -> Result<Self, Error> {
        check_gcm_iv(iv)?;
        Ok(Self(iv))
    }
}

impl fmt::Debug for Iv<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Iv").finish_non_exhaustive()
    }
}

/// An AES-GCM key that takes an IV of any length and makes tags of one
/// [`TagLength`], as WebCrypto's AES-GCM does; wiped on drop.
///
/// Prefer [`super::Key`], whose 96-bit nonces and full tags are what
/// protocols use; GCM hashes an IV of any other length into its counter,
/// which weakens its bounds. The caller owns IV uniqueness, as for a
/// [`super::Nonce`].
pub struct Key {
    // An `aead::Key`, so a 96-bit IV takes its path, compiled as when it had
    // no other caller.
    key: ManuallyDrop<super::Key>,
    tag_len: TagLength,
}

// All-zero is an `aead::Key` of zeroes and a full tag, as `Zeroable`
// requires. Once released, the key owns no memory beyond itself, so its own
// drop would only wipe what this one does; `ManuallyDrop` skips that second
// pass.
impl Drop for Key {
    fn drop(&mut self) {
        self.key.release();
        // Wipes the padding too, not only the key.
        zeroise_value(self);
    }
}

// SAFETY: all-zero is an all-zero `aead::Key` and a full tag.
zeroable!(unsafe impl Zeroable for Key);

impl fmt::Debug for Key {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Key")
            .field("algorithm", crate::cipher::aes(self.aes_gcm().key_len()))
            .finish_non_exhaustive()
    }
}

impl Key {
    /// Expands `key` for `algorithm`, to make tags of `tag_len`, failing with
    /// [`Error::WrongLength`] if it is not that algorithm's key length.
    pub fn new(
        algorithm: &'static Algorithm,
        key: &[u8],
        tag_len: TagLength,
    ) -> Result<Self, Error> {
        let aead = match algorithm.key_len {
            16 => &AES_128_GCM,
            24 => &AES_192_GCM,
            _ => &AES_256_GCM,
        };
        if key.len() != algorithm.key_len {
            return Err(Error::WrongLength);
        }
        Ok(Self {
            key: ManuallyDrop::new(super::Key::new(aead, key)?),
            tag_len,
        })
    }

    fn aes_gcm(&self) -> &AesGcm {
        match &self.key.0 {
            Inner::AesGcm(expanded) => &expanded.key,
            Inner::ChaCha20Poly1305(_) => unreachable!("`new` expands only AES"),
        }
    }

    /// The length of this key's tags, in bytes.
    pub fn tag_len(&self) -> usize {
        self.tag_len.bytes()
    }

    /// Encrypts `in_out` in place under `iv` and returns the tag.
    ///
    /// Fails with [`Error::WrongLength`], leaving `in_out` unchanged, if
    /// `aad`'s pieces together or `in_out` are past GCM's limit: 2^61 - 1 and
    /// 2^36 - 32 bytes.
    pub fn seal_in_place_separate_tag(
        &self,
        iv: Iv<'_>,
        aad: &[&[u8]],
        in_out: &mut [u8],
    ) -> Result<Tag, Error> {
        let mut tag = Tag {
            bytes: [0; 16],
            len: self.tag_len(),
        };
        match iv.0.try_into() {
            Ok(nonce) => {
                let nonce = Nonce::assume_unique_for_key(nonce);
                tag.bytes = self.key.seal_in_place_separate_tag(nonce, aad, in_out)?.0;
            }
            #[expect(
                clippy::indexing_slicing,
                reason = "tag.len is a TagLength's byte count, at most 16 = tag.bytes.len()"
            )]
            Err(_) => {
                let key = self.aes_gcm();
                let bytes = &mut tag.bytes[..tag.len];
                match single(aad) {
                    Some(aad) => key.encrypt_any(iv.0, aad, in_out, bytes),
                    None => gcm_pieces::encrypt(key, iv.0, aad, in_out, bytes),
                }?;
            }
        }
        Ok(tag)
    }

    /// Encrypts `in_out` in place under `iv` and appends the tag to it.
    ///
    /// Fails as [`Self::seal_in_place_separate_tag`] does.
    pub fn seal_in_place_append_tag<InOut>(
        &self,
        iv: Iv<'_>,
        aad: &[&[u8]],
        in_out: &mut InOut,
    ) -> Result<(), Error>
    where
        InOut: AsMut<[u8]> + for<'a> Extend<&'a u8>,
    {
        let tag = self.seal_in_place_separate_tag(iv, aad, in_out.as_mut())?;
        in_out.extend(tag.as_ref());
        Ok(())
    }

    /// Decrypts and verifies `in_out`, the ciphertext followed by its tag of
    /// [`Self::tag_len`] bytes, and returns the plaintext at its front.
    ///
    /// Fails with [`Error::WrongLength`], leaving `in_out` unchanged, if `iv`
    /// is one [`Iv::assume_unique_for_key`] refuses, whatever `in_out` holds,
    /// or past the sealing limits, and with [`Error::DecryptFailed`] if
    /// `in_out` is shorter than a tag or does not verify, clearing the
    /// ciphertext in the latter case.
    pub fn open_in_place<'a>(
        &self,
        iv: &[u8],
        aad: &[&[u8]],
        in_out: &'a mut [u8],
    ) -> Result<&'a mut [u8], Error> {
        check_gcm_iv(iv)?;
        let at = in_out
            .len()
            .checked_sub(self.tag_len())
            .ok_or(Error::DecryptFailed)?;
        let (in_out, tag) = in_out.split_at_mut(at);
        self.open(iv, aad, tag, in_out)?;
        Ok(in_out)
    }

    /// Decrypts and verifies `in_out` against the separate `tag`, and returns
    /// the plaintext.
    ///
    /// Fails with [`Error::WrongLength`], leaving `in_out` unchanged, if
    /// `tag` is not [`Self::tag_len`] bytes, past the sealing limits, or if
    /// `iv` is one [`Iv::assume_unique_for_key`] refuses, and with
    /// [`Error::DecryptFailed`], clearing `in_out`, if it does not verify.
    pub fn open_in_place_separate_tag<'a>(
        &self,
        iv: &[u8],
        aad: &[&[u8]],
        tag: &[u8],
        in_out: &'a mut [u8],
    ) -> Result<&'a mut [u8], Error> {
        if tag.len() != self.tag_len() {
            return Err(Error::WrongLength);
        }
        check_gcm_iv(iv)?;
        self.open(iv, aad, tag, in_out)?;
        Ok(in_out)
    }

    /// Opens `in_out` against `tag`, of this key's length, under an `iv` that
    /// [`check_gcm_iv`] accepts.
    fn open(&self, iv: &[u8], aad: &[&[u8]], tag: &[u8], in_out: &mut [u8]) -> Result<(), Error> {
        match (iv.try_into(), tag.try_into()) {
            (Ok(nonce), Ok(tag)) => {
                self.key
                    .open_in_place_separate_tag(nonce, aad, super::Tag(tag), in_out)?;
            }
            _ => {
                let key = self.aes_gcm();
                match single(aad) {
                    Some(aad) => key.decrypt_any(iv, aad, in_out, tag),
                    None => gcm_pieces::decrypt(key, iv, aad, in_out, tag),
                }?;
            }
        }
        Ok(())
    }
}

/// A tag [`Key`] sealed, of its [`TagLength`].
#[derive(Clone, Copy)]
pub struct Tag {
    bytes: [u8; 16],
    len: usize,
}

impl fmt::Debug for Tag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Tag")
            .field("len", &self.len)
            .finish_non_exhaustive()
    }
}

impl AsRef<[u8]> for Tag {
    #[expect(
        clippy::indexing_slicing,
        reason = "len is a TagLength's byte count, at most 16 = bytes.len()"
    )]
    fn as_ref(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}
