// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::fmt;

use super::hash::{Hash, LegacySha1, Sha256, Sha384, Sha512};
use super::pkcs1;
use super::rsa;
use super::signature::rsa::{MIN_BITS as RSA_MIN_BITS, PublicKeyComponents};
use super::signature::{Buffer, Pkcs8, Spki};
use crate::error::{Error, KeyFormatError};
use crate::low;
use crate::mid::rsa_key_size::RsaKeySize;
use crate::mid::rsa_pub::MAX_PUBLIC_MODULUS_BYTES;

/// A public label that both sides must supply to RSA-OAEP.
/// Use [`Self::EMPTY`] when the protocol specifies no label.
///
/// The label and message cannot trade places.
///
/// ```compile_fail,E0308
/// # use rind::rsa::{EncryptingKey, OaepLabel};
/// # fn swapped(key: &EncryptingKey, message: &[u8]) {
/// let _ = key.encrypt(OaepLabel::EMPTY, message);
/// # }
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OaepLabel<'a>(&'a [u8]);

impl<'a> OaepLabel<'a> {
    /// The empty OAEP label.
    pub const EMPTY: Self = Self(&[]);

    /// Borrows the label bytes.
    pub const fn new(bytes: &'a [u8]) -> Self {
        Self(bytes)
    }

    /// Returns the label bytes.
    pub const fn as_bytes(&self) -> &'a [u8] {
        self.0
    }
}

impl AsRef<[u8]> for OaepLabel<'_> {
    fn as_ref(&self) -> &[u8] {
        self.as_bytes()
    }
}

/// An RSA-OAEP algorithm: a hash, which MGF1 also uses.
#[derive(PartialEq, Eq)]
pub struct OaepAlgorithm {
    hash: OaepHash,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OaepHash {
    Sha1,
    Sha256,
    Sha384,
    Sha512,
}

impl fmt::Debug for OaepAlgorithm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("OaepAlgorithm").field(&self.hash).finish()
    }
}

macro_rules! with_oaep_hash {
    ($hash:expr, |$H:ident| $body:expr) => {
        match $hash {
            OaepHash::Sha1 => {
                type $H = LegacySha1;
                $body
            }
            OaepHash::Sha256 => {
                type $H = Sha256;
                $body
            }
            OaepHash::Sha384 => {
                type $H = Sha384;
                $body
            }
            OaepHash::Sha512 => {
                type $H = Sha512;
                $body
            }
        }
    };
}

/// RSA-OAEP with SHA-256 and MGF1 with SHA-256.
pub const OAEP_SHA256: OaepAlgorithm = OaepAlgorithm {
    hash: OaepHash::Sha256,
};

/// RSA-OAEP with SHA-384 and MGF1 with SHA-384.
pub const OAEP_SHA384: OaepAlgorithm = OaepAlgorithm {
    hash: OaepHash::Sha384,
};

/// RSA-OAEP with SHA-512 and MGF1 with SHA-512.
pub const OAEP_SHA512: OaepAlgorithm = OaepAlgorithm {
    hash: OaepHash::Sha512,
};

/// RSA-OAEP with SHA-1 and MGF1 with SHA-1, JWE's `RSA-OAEP`.
///
/// OAEP relies on no collision resistance, which SHA-1 lacks, but new
/// protocols should use SHA-256.
pub const OAEP_SHA1: OaepAlgorithm = OaepAlgorithm {
    hash: OaepHash::Sha1,
};

/// A two-prime RSA private key, with a modulus of 2048 to 8192 bits, bound
/// to the one RSA-OAEP algorithm it decrypts, and its public key.
pub struct DecryptingKey {
    key: rsa::SigningKey,
    public: EncryptingKey,
}

impl DecryptingKey {
    /// Generates a key of `size` for `algorithm` from the system random
    /// source.
    ///
    /// This is slow: about 30 milliseconds for 2048 bits, and 15 seconds or
    /// more for 8192 bits, with no upper bound. Its timing reveals only which
    /// candidate primes it discards.
    pub fn generate(algorithm: &'static OaepAlgorithm, size: RsaKeySize) -> Result<Self, Error> {
        Self::new(algorithm, rsa::SigningKey::generate(size)?)
    }

    /// Loads a PKCS#8 v1 RSA private key for `algorithm`, named
    /// `rsaEncryption`, `id-RSAES-OAEP`, or `id-ea-rsa`.
    pub fn from_pkcs8(algorithm: &'static OaepAlgorithm, der: &[u8]) -> Result<Self, Error> {
        Self::new(algorithm, rsa::SigningKey::from_pkcs8_der(der)?)
    }

    /// Loads a PKCS#1 `RSAPrivateKey` for `algorithm`.
    pub fn from_pkcs1(algorithm: &'static OaepAlgorithm, der: &[u8]) -> Result<Self, Error> {
        Self::new(algorithm, rsa::SigningKey::from_pkcs1_der(der)?)
    }

    fn new(algorithm: &'static OaepAlgorithm, key: rsa::SigningKey) -> Result<Self, Error> {
        // A private key's modulus may be 2047 bits, which the public key refuses.
        let public = EncryptingKey::checked(algorithm, key.public_key())?;
        Ok(Self { key, public })
    }

    fn algorithm(&self) -> &'static OaepAlgorithm {
        self.public.algorithm()
    }

    /// Returns the public key, which encrypts to this key with its
    /// algorithm.
    pub fn public_key(&self) -> &EncryptingKey {
        &self.public
    }

    /// Decrypts `ciphertext`, which must have been encrypted with `label`.
    ///
    /// Every malformed ciphertext, of the wrong length, not below the
    /// modulus, or with bad padding, fails with the same
    /// [`Error::DecryptFailed`], and bad padding takes as long to find as
    /// good, so a caller that reveals the failure is no padding oracle.
    pub fn decrypt(&self, ciphertext: &[u8], label: OaepLabel<'_>) -> Result<Plaintext, Error> {
        let _entry = low::Entry::new_secret();
        with_oaep_hash!(self.algorithm().hash, |H| self
            .decrypt_with::<H>(ciphertext, label.as_bytes()))
    }

    fn decrypt_with<H: Hash>(&self, ciphertext: &[u8], label: &[u8]) -> Result<Plaintext, Error> {
        let mut output = [0; MAX_PUBLIC_MODULUS_BYTES];
        let plaintext = self.key.decrypt_oaep::<H>(&mut output, ciphertext, label)?;
        Ok(Plaintext(Buffer::from_slice(plaintext)))
    }

    /// Encodes the private key as PKCS#8.
    pub fn to_pkcs8(&self) -> Pkcs8 {
        Pkcs8::encoded(self.key.to_pkcs8_der(&mut [0; rsa::MAX_PKCS8_LEN]))
    }
}

impl fmt::Debug for DecryptingKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DecryptingKey")
            .field("algorithm", self.algorithm())
            .finish_non_exhaustive()
    }
}

impl Drop for DecryptingKey {
    fn drop(&mut self) {
        // The private key wipes itself. Wiping this, which is not secret,
        // lets `tests/zeroing.rs` check every byte.
        low::zeroise_value(&mut self.public);
    }
}

/// An RSA public key, with a modulus of 2048 to 8192 bits, bound to the one
/// RSA-OAEP algorithm it encrypts with.
///
/// Its bytes are its PKCS#1 `RSAPublicKey` DER, however it was given.
#[derive(Clone)]
pub struct EncryptingKey {
    key: rsa::VerifyingKey,
    algorithm: low::ZeroableRef<OaepAlgorithm>,
    // Aligned like the key's `u64` words, which is 4 bytes on i686 and 8 on
    // armv7, so any padding a `DecryptingKey` needs falls inside this value,
    // which its drop wipes whole.
    encoding: Buffer<{ rsa::MAX_PUBLIC_KEY_LEN }>,
    _align: [u64; 0],
}

// SAFETY: words, bytes, lengths, and a `ZeroableRef`, all valid at zero.
low::zeroable!(unsafe impl Zeroable for EncryptingKey);

impl EncryptingKey {
    /// Parses a PKCS#1 `RSAPublicKey` for `algorithm`.
    pub fn from_pkcs1(algorithm: &'static OaepAlgorithm, der: &[u8]) -> Result<Self, Error> {
        Self::checked(algorithm, rsa::VerifyingKey::from_pkcs1_der(der)?)
    }

    /// Parses a public key for `algorithm` from its `SubjectPublicKeyInfo`
    /// DER, naming `rsaEncryption`, `id-RSAES-OAEP`, or `id-ea-rsa` with
    /// `NULL` parameters or none.
    pub fn from_spki(algorithm: &'static OaepAlgorithm, der: &[u8]) -> Result<Self, Error> {
        Self::checked(algorithm, rsa::VerifyingKey::from_spki_der(der)?)
    }

    /// Loads a key for `algorithm` from its big-endian modulus and exponent,
    /// as a JWK carries them.
    pub fn from_components(
        algorithm: &'static OaepAlgorithm,
        components: &PublicKeyComponents<impl AsRef<[u8]>>,
    ) -> Result<Self, Error> {
        Self::checked(
            algorithm,
            rsa::VerifyingKey::from_components(components.n.as_ref(), components.e.as_ref())?,
        )
    }

    /// Refuses a key below 2048 bits, which [`rsa::VerifyingKey`] takes for
    /// legacy verification.
    fn checked(algorithm: &'static OaepAlgorithm, key: rsa::VerifyingKey) -> Result<Self, Error> {
        match key.modulus_len_bits() >= RSA_MIN_BITS {
            true => Ok(Self::new_unchecked(algorithm, key)),
            false => Err(KeyFormatError::RsaModulus.into()),
        }
    }

    fn new_unchecked(algorithm: &'static OaepAlgorithm, key: rsa::VerifyingKey) -> Self {
        Self {
            encoding: Buffer::encoded(key.to_pkcs1_der(&mut [0; rsa::MAX_PUBLIC_KEY_LEN])),
            algorithm: low::ZeroableRef::new(algorithm),
            key,
            _align: [],
        }
    }

    fn algorithm(&self) -> &'static OaepAlgorithm {
        self.algorithm.get()
    }

    /// Encrypts `message` with `label`, which may be empty, returning a
    /// ciphertext as long as the modulus.
    ///
    /// A message longer than [`Self::max_message_len`] fails with
    /// [`Error::WrongLength`].
    pub fn encrypt(&self, message: &[u8], label: OaepLabel<'_>) -> Result<Ciphertext, Error> {
        with_oaep_hash!(self.algorithm().hash, |H| self
            .encrypt_with::<H>(message, label.as_bytes()))
    }

    fn encrypt_with<H: Hash>(&self, message: &[u8], label: &[u8]) -> Result<Ciphertext, Error> {
        let mut output = [0; MAX_PUBLIC_MODULUS_BYTES];
        let ciphertext = self.key.encrypt_oaep::<H>(&mut output, message, label)?;
        Ok(Ciphertext(Buffer::from_slice(ciphertext)))
    }

    /// Returns the longest message this key encrypts: the modulus length,
    /// less twice the hash length and two.
    pub fn max_message_len(&self) -> usize {
        with_oaep_hash!(self.algorithm().hash, |H| pkcs1::oaep_max_message_len::<H>(
            self.key.modulus_len_bits().div_ceil(8)
        ))
    }

    /// The modulus's length in bits.
    pub fn modulus_bits(&self) -> usize {
        self.key.modulus_len_bits()
    }

    /// The modulus as a big-endian unsigned integer, without leading zeros,
    /// borrowed from the key's PKCS#1 encoding.
    #[expect(
        clippy::indexing_slicing,
        reason = "component ranges are computed from the same bounded encoding"
    )]
    pub fn modulus(&self) -> &[u8] {
        let der = self.as_ref();
        let [start, end, _, _] = self.key.component_ranges(der.len());
        &der[start..end]
    }

    /// The public exponent as a big-endian unsigned integer, without leading
    /// zeros, borrowed from the key's PKCS#1 encoding.
    #[expect(
        clippy::indexing_slicing,
        reason = "component ranges are computed from the same bounded encoding"
    )]
    pub fn exponent(&self) -> &[u8] {
        let der = self.as_ref();
        let [_, _, start, end] = self.key.component_ranges(der.len());
        &der[start..end]
    }

    /// Encodes the key as a `SubjectPublicKeyInfo` naming `rsaEncryption`
    /// with `NULL` parameters.
    pub fn to_spki(&self) -> Spki {
        Spki::encoded(self.key.to_spki_der(&mut [0; rsa::MAX_SPKI_LEN]))
    }
}

impl AsRef<[u8]> for EncryptingKey {
    fn as_ref(&self) -> &[u8] {
        self.encoding.as_ref()
    }
}

impl fmt::Debug for EncryptingKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("EncryptingKey")
            .field("algorithm", self.algorithm())
            .field("bytes", &self.as_ref())
            .finish()
    }
}

/// An RSA-OAEP ciphertext, as long as the modulus.
#[must_use = "an RSA-OAEP ciphertext must be sent or decrypted"]
#[derive(Clone)]
pub struct Ciphertext(Buffer<MAX_PUBLIC_MODULUS_BYTES>);

impl AsRef<[u8]> for Ciphertext {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

impl fmt::Debug for Ciphertext {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Ciphertext").field(&self.as_ref()).finish()
    }
}

/// A decrypted message.
#[must_use = "an RSA-OAEP plaintext must be processed"]
pub struct Plaintext(Buffer<MAX_PUBLIC_MODULUS_BYTES>);

impl AsRef<[u8]> for Plaintext {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

impl Drop for Plaintext {
    fn drop(&mut self) {
        low::zeroise_value(&mut self.0);
    }
}

impl fmt::Debug for Plaintext {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Plaintext").finish_non_exhaustive()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::low::ct;

    const ALGORITHMS: [&OaepAlgorithm; 4] = [&OAEP_SHA1, &OAEP_SHA256, &OAEP_SHA384, &OAEP_SHA512];

    /// Keys whose modulus fills a whole number of words, or not, or bytes:
    /// at 2049 bits EM's first octet holds the modulus's top bit.
    const KEYS: [&[u8]; 4] = [
        include_bytes!("rsa/rsa2048.pkcs8.der"),
        include_bytes!("rsa/rsa2049.pkcs8.der"),
        include_bytes!("rsa/rsa2056.pkcs8.der"),
        include_bytes!("rsa/rsa4096.pkcs8.der"),
    ];

    #[test]
    fn algorithms_are_distinct() {
        crate::test::assert_distinct(&ALGORITHMS);
    }

    fn hash_len(algorithm: &OaepAlgorithm) -> usize {
        match algorithm.hash {
            OaepHash::Sha1 => 20,
            OaepHash::Sha256 => 32,
            OaepHash::Sha384 => 48,
            OaepHash::Sha512 => 64,
        }
    }

    #[test]
    fn round_trip() {
        for der in KEYS {
            for algorithm in ALGORITHMS {
                let key = DecryptingKey::from_pkcs8(algorithm, der).unwrap();
                // Through its PKCS#1 bytes and its SPKI, as a peer gets it.
                let spki = key.public_key().to_spki();
                for public in [
                    EncryptingKey::from_pkcs1(algorithm, key.public_key().as_ref()).unwrap(),
                    EncryptingKey::from_spki(algorithm, spki.as_ref()).unwrap(),
                ] {
                    // Each refuses the other's encoding.
                    assert!(EncryptingKey::from_pkcs1(algorithm, spki.as_ref()).is_err());
                    assert!(EncryptingKey::from_spki(algorithm, public.as_ref()).is_err());
                    assert_eq!(public.as_ref(), key.public_key().as_ref());
                    // Its components make the same key.
                    let (n, e) = (public.modulus(), public.exponent());
                    assert_eq!(n.len(), public.modulus_bits().div_ceil(8));
                    assert_ne!(n[0], 0);
                    assert_eq!(e, [1, 0, 1]);
                    let components = PublicKeyComponents { n, e };
                    let same = EncryptingKey::from_components(algorithm, &components).unwrap();
                    assert_eq!(same.as_ref(), public.as_ref());
                    assert_eq!(public.to_spki().as_ref(), spki.as_ref());
                    let max = public.max_message_len();
                    for (len, label) in [(0, &b""[..]), (1, b"label"), (max, b"")] {
                        let message = vec![0xa5; len];
                        let label = OaepLabel::new(label);
                        let ciphertext = public.encrypt(&message, label).unwrap();
                        assert_eq!(ciphertext.as_ref().len(), max + 2 * hash_len(algorithm) + 2);
                        let plaintext = key.decrypt(ciphertext.as_ref(), label).unwrap();
                        let plaintext = ct::public_bytes(plaintext.as_ref());
                        assert_eq!(plaintext.as_ref(), message);
                    }
                    assert_eq!(
                        public.encrypt(&vec![0; max + 1], OaepLabel::EMPTY).err(),
                        Some(Error::WrongLength)
                    );
                }
            }
        }
    }

    #[test]
    fn refuses_small_public_keys() {
        assert_eq!(
            EncryptingKey::from_pkcs1(&OAEP_SHA256, include_bytes!("rsa/rsa2047.pub.der")).err(),
            Some(KeyFormatError::RsaModulus.into())
        );
        // The private key rind-ring loads at 2047 bits is refused as well,
        // else its public key would be one this refuses.
        assert_eq!(
            DecryptingKey::from_pkcs8(&OAEP_SHA256, include_bytes!("rsa/rsa2047.pkcs8.der")).err(),
            Some(KeyFormatError::RsaModulus.into())
        );
        assert_eq!(
            DecryptingKey::from_pkcs1(&OAEP_SHA256, include_bytes!("rsa/rsa2047.der")).err(),
            Some(KeyFormatError::RsaModulus.into())
        );
    }
}
