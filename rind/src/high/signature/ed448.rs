// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Ed448's public API: key pairs and public keys.

use core::fmt;

use super::{Buffer, Pkcs8, Spki};
use crate::error::{Error, KeyFormatError};
use crate::high::asn1::{self, Type};
use crate::high::{pkcs8, spki};
use crate::low::{self, Entry, Zeroable, ct};
use crate::mid::ed448::{SigningKey, VerifyingKey};

/// An Ed448 public key: its 57 bytes, and the point they decode to.
#[derive(Clone)]
pub struct PublicKey(VerifyingKey);

// Bytes and a point's limbs.
impl Zeroable for PublicKey {}

impl PublicKey {
    /// Parses a public key from its 57 bytes, refusing one off the curve,
    /// not canonical, or of small order, which verifies signatures nobody
    /// made.
    pub fn new(bytes: &[u8]) -> Result<Self, Error> {
        VerifyingKey::from_bytes(bytes).map(Self)
    }

    /// Parses a public key from its `SubjectPublicKeyInfo` DER, which names
    /// `id-Ed448` (RFC 8410).
    pub fn from_spki(der: &[u8]) -> Result<Self, Error> {
        Self::new(spki::decode(der, &[&asn1::oid::id_ed448], None)?)
    }

    /// Encodes the public key as a `SubjectPublicKeyInfo` naming `id-Ed448`.
    pub fn to_spki(&self) -> Spki {
        Spki(Buffer::encode(|output| {
            spki::encode(self.as_ref(), &asn1::oid::id_ed448, None, output)
        }))
    }

    /// Verifies pure Ed448 `signature` over `message`, with the empty
    /// context, refusing a malformed signature.
    pub fn verify(&self, message: &[u8], signature: &[u8]) -> Result<(), Error> {
        self.0.verify(signature, message)
    }
}

impl AsRef<[u8]> for PublicKey {
    fn as_ref(&self) -> &[u8] {
        self.0.bytes()
    }
}

impl fmt::Debug for PublicKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("PublicKey").field(&self.as_ref()).finish()
    }
}

/// An Ed448 signature: 114 bytes.
#[derive(Clone, Copy)]
pub struct Signature([u8; 114]);

impl AsRef<[u8]> for Signature {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl fmt::Debug for Signature {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Signature").field(&self.as_ref()).finish()
    }
}

/// An Ed448 private key as its 57-byte seed, wiped on drop.
pub struct Seed([u8; 57]);

impl AsRef<[u8]> for Seed {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl fmt::Debug for Seed {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Seed").finish_non_exhaustive()
    }
}

impl Drop for Seed {
    fn drop(&mut self) {
        low::zeroise(&mut self.0);
    }
}

/// An Ed448 private key and its public key.
pub struct KeyPair {
    key: SigningKey,
    public: PublicKey,
}

impl KeyPair {
    /// Generates a key pair from the system random source.
    pub fn generate() -> Result<Self, Error> {
        Ok(Self::new(SigningKey::generate()?))
    }

    /// Loads a PKCS#8 Ed448 key, refused if it carries a public key (v2,
    /// RFC 5958) that does not match.
    ///
    /// This also takes PKCS#8 v1, which carries no public key: common tools
    /// write v1, and such a key is no less valid.
    pub fn from_pkcs8(der: &[u8]) -> Result<Self, Error> {
        let _entry = Entry::new_secret();
        let p8 = pkcs8::Key::decode(der, &[&asn1::oid::id_ed448], None)?;
        let seed = asn1::OctetString::from_bytes(p8.private_key())
            .map_err(|e| Error::from(KeyFormatError::Asn1(e)))?;
        let pair = Self::from_seed(seed.as_octets())?;
        match p8.public_key() {
            Some(public) if public != pair.public.as_ref() => {
                Err(KeyFormatError::MismatchedPkcs8PublicKey.into())
            }
            _ => Ok(pair),
        }
    }

    /// Loads a 57-byte seed, as a JWK's `d` holds it, deriving its public
    /// key.
    ///
    /// Prefer [`Self::from_seed_and_public_key`] when the public key is at
    /// hand, which checks it.
    pub fn from_seed(seed: &[u8]) -> Result<Self, Error> {
        let seed = seed.try_into().map_err(|_| KeyFormatError::WrongLength)?;
        Ok(Self::new(SigningKey::from_seed(seed)))
    }

    /// Loads a 57-byte seed, refused unless `public_key` is its public key.
    ///
    /// This suits a JWK's `d` and `x`.
    pub fn from_seed_and_public_key(seed: &[u8], public_key: &[u8]) -> Result<Self, Error> {
        let pair = Self::from_seed(seed)?;
        match pair.public.as_ref() == public_key {
            true => Ok(pair),
            false => Err(KeyFormatError::MismatchedPublicKey.into()),
        }
    }

    fn new(key: SigningKey) -> Self {
        let public = PublicKey(key.verifying_key().clone());
        Self { key, public }
    }

    /// Returns the public key, which verifies what this key pair signs.
    pub fn public_key(&self) -> &PublicKey {
        &self.public
    }

    /// Signs `message` with pure Ed448 and the empty context.
    pub fn sign(&self, message: &[u8]) -> Signature {
        Signature(self.key.sign(message))
    }

    /// Encodes the key pair as PKCS#8 v2 (RFC 5958).
    pub fn to_pkcs8(&self) -> Pkcs8 {
        Pkcs8(Buffer::encode(|output| self.encode_pkcs8(true, output)))
    }

    /// Encodes the private key as PKCS#8 v1 (RFC 8410), its seed without its
    /// public key, as OpenSSL writes it.
    pub fn to_pkcs8v1(&self) -> Pkcs8 {
        Pkcs8(Buffer::encode(|output| self.encode_pkcs8(false, output)))
    }

    /// RFC 8410's `CurvePrivateKey`, the seed in an OCTET STRING, with the
    /// public key if `with_public_key`.
    fn encode_pkcs8<'a>(
        &self,
        with_public_key: bool,
        output: &'a mut [u8],
    ) -> Result<&'a [u8], Error> {
        let _entry = Entry::new_secret();
        let mut private_key = [0u8; 59];
        asn1::OctetString::new(self.key.seed())
            .encode(&mut asn1::Encoder::new(&mut private_key))
            .map_err(|_| Error::WrongLength)?;
        let bytes = pkcs8::Key::construct(
            &private_key,
            with_public_key.then_some(self.public.as_ref()),
            asn1::oid::id_ed448.clone(),
            None,
        )
        .encode(output)?;
        ct::public_slice(bytes);
        Ok(bytes)
    }

    /// Returns the private key's 57-byte seed, as a JWK's `d` holds it.
    ///
    /// This is what [`Self::from_seed_and_public_key`] loads; prefer
    /// [`Self::to_pkcs8`] for stored keys.
    pub fn to_seed(&self) -> Seed {
        let _entry = Entry::new_secret();
        Seed(*self.key.seed())
    }
}

impl fmt::Debug for KeyPair {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("KeyPair")
            .field("public_key", &self.public.as_ref())
            .finish_non_exhaustive()
    }
}

impl Drop for KeyPair {
    fn drop(&mut self) {
        // Not secret, but wiping it lets `tests/zeroing.rs` check every byte.
        low::zeroise_value(&mut self.public);
    }
}
