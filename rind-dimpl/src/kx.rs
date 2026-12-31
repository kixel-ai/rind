use std::fmt;
use std::marker::PhantomData;

use dimpl::crypto::{ActiveKeyExchange, Buf, NamedGroup, SupportedKxGroup};
use dimpl::{CryptoError, CryptoOperation};
use rind::agreement::{Algorithm, EcdhP256, EcdhP384, PrivateKey, PublicKey, X25519};

use crate::spki::{self, Spki};

#[derive(Debug)]
struct Group<A> {
    name: NamedGroup,
    algorithm: PhantomData<fn() -> A>,
    /// How a share wrapped in a `SubjectPublicKeyInfo` names the group.
    spki: Spki,
}

/// Key exchange groups, in order of preference.
pub(crate) static ALL: &[&dyn SupportedKxGroup] = &[
    &Group::<X25519> {
        name: NamedGroup::X25519,
        algorithm: PhantomData,
        spki: Spki::X25519,
    },
    &Group::<EcdhP256> {
        name: NamedGroup::Secp256r1,
        algorithm: PhantomData,
        spki: Spki::Curve(&spki::P256),
    },
    &Group::<EcdhP384> {
        name: NamedGroup::Secp384r1,
        algorithm: PhantomData,
        spki: Spki::Curve(&spki::P384),
    },
];

impl<A: Algorithm + 'static> SupportedKxGroup for Group<A> {
    fn name(&self) -> NamedGroup {
        self.name
    }

    fn start_exchange(&self, mut pub_key: Buf) -> Result<Box<dyn ActiveKeyExchange>, CryptoError> {
        let key = PrivateKey::<A>::generate().or(Err(CryptoError::OperationFailed(
            CryptoOperation::GenerateEphemeralKey,
        )))?;
        pub_key.clear();
        pub_key.extend_from_slice(key.public_key().as_ref());
        Ok(Box::new(Exchange {
            group: self.name,
            key,
            pub_key,
            spki: self.spki,
        }))
    }
}

struct Exchange<A: Algorithm> {
    group: NamedGroup,
    key: PrivateKey<A>,
    pub_key: Buf,
    spki: Spki,
}

impl<A: Algorithm> fmt::Debug for Exchange<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Exchange")
            .field("group", &self.group())
            .finish_non_exhaustive()
    }
}

impl<A: Algorithm> Exchange<A> {
    /// The key `share` holds, read as dimpl's aws-lc-rs provider reads it.
    ///
    /// A `SubjectPublicKeyInfo` naming the group gives its key; X25519 reads
    /// the share raw unless that key is 32 bytes. A NIST point may be
    /// uncompressed, compressed, or hybrid.
    fn peer(&self, share: &[u8]) -> Result<PublicKey<A>, rind::Error> {
        let nist = self.group != NamedGroup::X25519;
        PublicKey::new(match self.spki.key(share) {
            Some(key) if nist || key.len() == 32 => key,
            _ => share,
        })
    }
}

impl<A: Algorithm> ActiveKeyExchange for Exchange<A> {
    fn pub_key(&self) -> &[u8] {
        &self.pub_key
    }

    fn complete(self: Box<Self>, peer_pub: &[u8], out: &mut Buf) -> Result<(), CryptoError> {
        // Covers a malformed or off-curve point, and X25519's all-zero output
        // from a low-order point (RFC 7748 section 6.1).
        let secret = self
            .peer(peer_pub)
            .and_then(|peer| self.key.agree(&peer))
            .map_err(|_| CryptoError::InvalidPublicKey(self.group))?;
        out.clear();
        out.extend_from_slice(secret.as_ref());
        Ok(())
    }

    fn group(&self) -> NamedGroup {
        self.group
    }
}
