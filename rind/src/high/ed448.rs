// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use crate::Error;
use crate::error::KeyFormatError;
use crate::high::asn1::{self, Type, pkix};
use crate::high::pkcs8;
use crate::low::{Entry, Zeroable, ct};
use crate::mid::ed448;
use crate::mid::rng::{RandomSource, SystemRandom};

/// An Ed448 verification public key.
#[derive(Clone, Debug)]
pub(crate) struct Ed448VerifyingKey(ed448::VerifyingKey);

impl Zeroable for Ed448VerifyingKey {}

impl Ed448VerifyingKey {
    /// Encode in `SubjectPublicKeyInfo` DER format (RFC 8410, `id-Ed448`).
    pub(crate) fn to_spki_der<'a>(&self, output: &'a mut [u8]) -> Result<&'a [u8], Error> {
        let pub_key_buffer = self.as_bytes();
        let spki = pkix::SubjectPublicKeyInfo {
            algorithm: pkix::AlgorithmIdentifier {
                algorithm: asn1::oid::id_ed448.clone(),
                parameters: None,
            },
            subjectPublicKey: asn1::BitString::new(&pub_key_buffer[..]),
        };

        let len = spki
            .encode(&mut asn1::Encoder::new(output))
            .map_err(|_| Error::WrongLength)?;
        #[expect(
            clippy::indexing_slicing,
            reason = "encode returns the bytes it wrote into output, so len <= output.len()"
        )]
        Ok(&output[..len])
    }

    /// Decode from the 57-byte Ed448 public key encoding, refusing non-canonical,
    /// off-curve, and small-order points.
    pub(crate) fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        let _entry = Entry::new_public();
        if has_small_order(bytes) {
            return Err(KeyFormatError::SmallOrder.into());
        }
        ed448::VerifyingKey::from_bytes(bytes).map(Self)
    }

    pub(crate) fn as_bytes(&self) -> [u8; 57] {
        self.0.as_bytes()
    }

    pub(crate) fn bytes(&self) -> &[u8; 57] {
        self.0.bytes()
    }

    pub(crate) fn verify(&self, signature: &[u8], message: &[u8]) -> Result<(), Error> {
        let _entry = Entry::new_public();
        self.0.verify(
            signature.try_into().map_err(|_| Error::BadSignature)?,
            message,
        )
    }
}

/// Whether `bytes` encodes one of the four small-order points of Ed448:
/// `(0, 1)` (order 1), `(0, p - 1)` (order 2), and `(±1, 0)` (order 4).
pub(crate) fn has_small_order(bytes: &[u8]) -> bool {
    let Ok(arr): Result<[u8; 57], _> = bytes.try_into() else {
        return false;
    };
    // Only consider well-formed sign bytes (`0x00` or `0x80`); malformed sign
    // bytes fail canonical decoding with `NotOnCurve`.
    if arr[56] != 0x00 && arr[56] != 0x80 {
        return false;
    }
    let y = &arr[..56];
    // y = 0: (±1, 0), order 4
    let is_zero = y == [0u8; 56];
    // y = 1: (0, 1), identity (note x=0 with sign=1 is non-canonical, also rejected)
    let mut one = [0u8; 56];
    one[0] = 1;
    let is_one = y == one;
    // y = p - 1: (0, -1), order 2 (p = 2^448 - 2^224 - 1 => p - 1 has byte 0 = 0xfe, byte 28 = 0xfe, rest 0xff)
    let mut p_minus_one = [0xffu8; 56];
    p_minus_one[0] = 0xfe;
    p_minus_one[28] = 0xfe;
    let is_neg_one = y == p_minus_one;

    is_zero || ((is_one || is_neg_one) && arr[56] == 0x00)
}

/// An Ed448 signing private key.
pub(crate) struct Ed448SigningKey(ed448::SigningKey);

impl Ed448SigningKey {
    /// Generate a new signing key.
    pub(crate) fn generate() -> Result<Self, Error> {
        let _entry = Entry::new_secret();
        let mut seed = [0u8; 57];
        SystemRandom.fill(&mut seed)?;
        Ok(Self(ed448::SigningKey::from_seed(&seed)))
    }

    /// Sign `message`.
    pub(crate) fn sign(&self, message: &[u8]) -> [u8; 114] {
        let _entry = Entry::new_secret();
        self.0.sign(message)
    }

    /// Return the corresponding public key.
    pub(crate) fn public_key(&self) -> Ed448VerifyingKey {
        let _entry = Entry::new_public();
        Ed448VerifyingKey(self.0.verifying_key().clone())
    }

    /// Load an Ed448 private key in PKCS#8 format (v1 RFC 8410 or v2 RFC 5958).
    pub(crate) fn from_pkcs8_der(bytes: &[u8]) -> Result<Self, Error> {
        let _entry = Entry::new_secret();
        let p8 = pkcs8::Key::decode(bytes, &[&asn1::oid::id_ed448], None)?;
        let key = asn1::OctetString::from_bytes(p8.private_key())
            .map_err(|e| Error::from(KeyFormatError::Asn1(e)))
            .and_then(|pk| Self::from_bytes(pk.as_octets()))?;

        if let Some(alleged_pub_key) = p8.public_key() {
            let actual_pub_key = key.public_key().as_bytes();
            if alleged_pub_key != actual_pub_key {
                return Err(KeyFormatError::MismatchedPkcs8PublicKey.into());
            }
        }
        Ok(key)
    }

    /// Encode this private key in PKCS#8 DER format: v2 if `with_public_key`, else v1.
    pub(crate) fn to_pkcs8_der<'a>(
        &self,
        with_public_key: bool,
        output: &'a mut [u8],
    ) -> Result<&'a [u8], Error> {
        let _entry = Entry::new_secret();
        let mut private_key_buf = [0u8; 59];
        let private_key_len = asn1::OctetString::new(self.0.as_seed_bytes())
            .encode(&mut asn1::Encoder::new(&mut private_key_buf))
            .map_err(|_| Error::WrongLength)?;
        #[expect(
            clippy::indexing_slicing,
            reason = "encode returns the bytes written into private_key_buf, so private_key_len <= 59"
        )]
        let private_key_der = &private_key_buf[..private_key_len];

        let public_key = self.public_key().as_bytes();
        match pkcs8::Key::construct(
            private_key_der,
            with_public_key.then_some(&public_key[..]),
            asn1::oid::id_ed448.clone(),
            None,
        )
        .encode(output)
        {
            Ok(bytes) => {
                ct::public_slice(bytes);
                Ok(bytes)
            }
            Err(e) => Err(e),
        }
    }

    /// Load an Ed448 private key from a 57-byte seed.
    pub(crate) fn from_bytes(seed: &[u8]) -> Result<Self, Error> {
        let _entry = Entry::new_secret();
        seed.try_into()
            .map(|seed| Self(ed448::SigningKey::from_seed(&seed)))
            .map_err(|_| KeyFormatError::WrongLength.into())
    }

    /// Return the 57-byte seed, still secret.
    pub(crate) fn seed(&self) -> &[u8; 57] {
        self.0.as_seed_bytes()
    }
}
