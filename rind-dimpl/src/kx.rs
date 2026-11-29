use std::fmt;

use dimpl::crypto::{ActiveKeyExchange, Buf, NamedGroup, SupportedKxGroup};
use dimpl::{CryptoError, CryptoOperation};
use rind::agreement::{self, PrivateKey, PublicKey};

#[derive(Debug)]
struct Group {
    name: NamedGroup,
    algorithm: &'static agreement::Algorithm,
    /// The DER `AlgorithmIdentifier` a share wrapped in a
    /// `SubjectPublicKeyInfo` must name: X25519, or `id-ecPublicKey` with the
    /// curve's name.
    spki_algorithm: &'static [u8],
}

/// Key exchange groups, in order of preference.
pub(crate) static ALL: &[&dyn SupportedKxGroup] = &[
    &Group {
        name: NamedGroup::X25519,
        algorithm: &agreement::X25519,
        spki_algorithm: &[0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x6e],
    },
    &Group {
        name: NamedGroup::Secp256r1,
        algorithm: &agreement::ECDH_P256,
        spki_algorithm: &[
            0x30, 0x13, 0x06, 0x07, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01, 0x06, 0x08, 0x2a,
            0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07,
        ],
    },
    &Group {
        name: NamedGroup::Secp384r1,
        algorithm: &agreement::ECDH_P384,
        spki_algorithm: &[
            0x30, 0x10, 0x06, 0x07, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01, 0x06, 0x05, 0x2b,
            0x81, 0x04, 0x00, 0x22,
        ],
    },
];

impl SupportedKxGroup for Group {
    fn name(&self) -> NamedGroup {
        self.name
    }

    fn start_exchange(&self, mut pub_key: Buf) -> Result<Box<dyn ActiveKeyExchange>, CryptoError> {
        let key = PrivateKey::generate(self.algorithm)
            .map_err(|_| CryptoError::OperationFailed(CryptoOperation::GenerateEphemeralKey))?;
        pub_key.clear();
        pub_key.extend_from_slice(key.public_key().as_ref());
        Ok(Box::new(Exchange {
            group: self.name,
            key,
            pub_key,
            spki_algorithm: self.spki_algorithm,
        }))
    }
}

struct Exchange {
    group: NamedGroup,
    key: PrivateKey,
    pub_key: Buf,
    spki_algorithm: &'static [u8],
}

impl fmt::Debug for Exchange {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Exchange")
            .field("group", &self.group())
            .finish_non_exhaustive()
    }
}

/// Uncompressed P-384, the longest point a share is rewritten to.
const MAX_POINT: usize = 97;

impl Exchange {
    /// `share` as [`PrivateKey::agree`] takes it, read as dimpl's aws-lc-rs
    /// provider reads it.
    ///
    /// A `SubjectPublicKeyInfo` naming the group gives its key, with any bytes
    /// after it ignored; X25519 reads the share raw unless that key is 32
    /// bytes. A NIST point may then be compressed, or hybrid (prefix `0x06`
    /// or `0x07`) if the prefix's low bit is `y`'s, and is rewritten
    /// uncompressed.
    fn peer<'a>(
        &self,
        share: &'a [u8],
        point: &'a mut [u8; MAX_POINT],
    ) -> Result<&'a [u8], rind::Error> {
        let nist = self.group != NamedGroup::X25519;
        let key = match spki_key(self.spki_algorithm, share) {
            Some(key) if nist || key.len() == 32 => key,
            _ => share,
        };
        match key.split_first() {
            // `PublicKey::new` leaves an X25519 key as it is.
            Some((0x02 | 0x03, _)) => {
                let public = PublicKey::new(self.key.algorithm(), key)?;
                let out = point
                    .get_mut(..public.as_ref().len())
                    .ok_or(rind::Error::WrongLength)?;
                out.copy_from_slice(public.as_ref());
                Ok(out)
            }
            Some((&prefix @ (0x06 | 0x07), xy))
                if nist && xy.last().is_some_and(|y| (y & 1) == (prefix & 1)) =>
            {
                let out = point.get_mut(..key.len()).ok_or(rind::Error::WrongLength)?;
                if let [tag, coordinates @ ..] = &mut *out {
                    *tag = 0x04;
                    coordinates.copy_from_slice(xy);
                }
                Ok(out)
            }
            _ => Ok(key),
        }
    }
}

/// The key in `share`'s DER `SubjectPublicKeyInfo` if it names `algorithm`,
/// ignoring any bytes after it, as aws-lc's `EVP_parse_public_key` does.
///
/// Every length is read as one byte: DER writes a length under 128 that way,
/// and a valid key of these groups needs none longer.
fn spki_key<'a>(algorithm: &[u8], share: &'a [u8]) -> Option<&'a [u8]> {
    let [0x30, len, rest @ ..] = share else {
        return None;
    };
    let [0x03, bits, 0x00, key @ ..] = rest.get(..usize::from(*len))?.strip_prefix(algorithm)?
    else {
        return None;
    };
    (usize::from(*bits) == key.len() + 1).then_some(key)
}

impl ActiveKeyExchange for Exchange {
    fn pub_key(&self) -> &[u8] {
        &self.pub_key
    }

    fn complete(self: Box<Self>, peer_pub: &[u8], out: &mut Buf) -> Result<(), CryptoError> {
        // Covers a malformed or off-curve point, and X25519's all-zero output
        // from a low-order point (RFC 7748 section 6.1).
        let mut point = [0; MAX_POINT];
        let secret = self
            .peer(peer_pub, &mut point)
            .and_then(|peer| self.key.agree(peer))
            .map_err(|_| CryptoError::InvalidPublicKey(self.group))?;
        out.clear();
        out.extend_from_slice(secret.as_ref());
        Ok(())
    }

    fn group(&self) -> NamedGroup {
        self.group
    }
}
