use alloc::boxed::Box;
use core::marker::PhantomData;

use crypto::SupportedKxGroup;
use rind::agreement;
use rustls::crypto;
use rustls::ffdhe_groups::FfdheGroup;

mod hybrid;
mod mlkem;

/// Key exchange with X25519.
pub static X25519: &dyn SupportedKxGroup = &X25519_GROUP;

static X25519_GROUP: KxGroup<agreement::X25519> = KxGroup::new(rustls::NamedGroup::X25519);

/// Key exchange with ECDH on P-256, also known as secp256r1.
pub static SECP256R1: &dyn SupportedKxGroup = &SECP256R1_GROUP;

static SECP256R1_GROUP: KxGroup<agreement::EcdhP256> = KxGroup::new(rustls::NamedGroup::secp256r1);

/// Key exchange with ECDH on P-384, also known as secp384r1.
pub static SECP384R1: &dyn SupportedKxGroup = &SECP384R1_GROUP;

static SECP384R1_GROUP: KxGroup<agreement::EcdhP384> = KxGroup::new(rustls::NamedGroup::secp384r1);

/// Hybrid key exchange with X25519 and ML-KEM-768, for TLS 1.3 only.
pub static X25519MLKEM768: &dyn SupportedKxGroup = &hybrid::Hybrid {
    classical: &X25519_GROUP,
    post_quantum: &MLKEM768_GROUP,
    layout: hybrid::Layout {
        classical_share_len: 32,
        post_quantum_client_share_len: mlkem::MlKem768::ENCAPS_LEN,
        post_quantum_server_share_len: mlkem::MlKem768::CIPHERTEXT_LEN,
        post_quantum_first: true,
    },
    name: rustls::NamedGroup::X25519MLKEM768,
};

/// Hybrid key exchange with ECDH on P-256 and ML-KEM-768, for TLS 1.3 only.
pub static SECP256R1MLKEM768: &dyn SupportedKxGroup = &hybrid::Hybrid {
    classical: &SECP256R1_GROUP,
    post_quantum: &MLKEM768_GROUP,
    layout: hybrid::Layout {
        classical_share_len: 65,
        post_quantum_client_share_len: mlkem::MlKem768::ENCAPS_LEN,
        post_quantum_server_share_len: mlkem::MlKem768::CIPHERTEXT_LEN,
        post_quantum_first: false,
    },
    name: rustls::NamedGroup::secp256r1MLKEM768,
};

/// Hybrid key exchange with ECDH on P-384 and ML-KEM-1024, for TLS 1.3 only.
pub static SECP384R1MLKEM1024: &dyn SupportedKxGroup = &hybrid::Hybrid {
    classical: &SECP384R1_GROUP,
    post_quantum: &MLKEM1024_GROUP,
    layout: hybrid::Layout {
        classical_share_len: 97,
        post_quantum_client_share_len: mlkem::MlKem1024::ENCAPS_LEN,
        post_quantum_server_share_len: mlkem::MlKem1024::CIPHERTEXT_LEN,
        post_quantum_first: false,
    },
    name: rustls::NamedGroup::secp384r1MLKEM1024,
};

/// Key exchange with ML-KEM-768 alone, for TLS 1.3 only.
pub static MLKEM768: &dyn SupportedKxGroup = &MLKEM768_GROUP;

static MLKEM768_GROUP: mlkem::MlKem768 = mlkem::MlKem768::new(rustls::NamedGroup::MLKEM768);

/// Key exchange with ML-KEM-1024 alone, for TLS 1.3 only.
pub static MLKEM1024: &dyn SupportedKxGroup = &MLKEM1024_GROUP;

static MLKEM1024_GROUP: mlkem::MlKem1024 = mlkem::MlKem1024::new(rustls::NamedGroup::MLKEM1024);

/// An elliptic-curve key exchange group.
#[derive(Debug)]
struct KxGroup<A: agreement::Algorithm> {
    name: rustls::NamedGroup,
    algorithm: PhantomData<A>,
}

impl<A: agreement::Algorithm> KxGroup<A> {
    const fn new(name: rustls::NamedGroup) -> Self {
        Self {
            name,
            algorithm: PhantomData,
        }
    }

    fn generate(&self) -> Result<Active<A>, rustls::Error> {
        let priv_key = agreement::PrivateKey::generate()
            .or(Err(rustls::Error::from(crypto::GetRandomFailed)))?;
        Ok(Active {
            group: self.name,
            priv_key,
        })
    }
}

impl<A: agreement::Algorithm + 'static> SupportedKxGroup for KxGroup<A> {
    fn start(&self) -> Result<Box<dyn crypto::ActiveKeyExchange>, rustls::Error> {
        Ok(Box::new(self.generate()?))
    }

    /// As the default, but with the private key on the stack, not in a box.
    fn start_and_complete(
        &self,
        peer: &[u8],
    ) -> Result<crypto::CompletedKeyExchange, rustls::Error> {
        let active = self.generate()?;
        Ok(crypto::CompletedKeyExchange {
            group: self.name,
            pub_key: active.share().to_vec(),
            secret: crypto::SharedSecret::from(active.agree(peer)?.as_ref()),
        })
    }

    fn ffdhe_group(&self) -> Option<FfdheGroup<'static>> {
        None
    }

    fn name(&self) -> rustls::NamedGroup {
        self.name
    }
}

struct Active<A: agreement::Algorithm> {
    group: rustls::NamedGroup,
    priv_key: agreement::PrivateKey<A>,
}

impl<A: agreement::Algorithm> Active<A> {
    /// The shared secret, by reference, so that a hybrid's key is wiped where
    /// it lies.
    ///
    /// TLS takes only uncompressed points (RFC 8446 section 4.2.8.2, RFC 8422
    /// section 5.1.1), where rind parses compressed and hybrid ones too.
    fn agree(&self, peer: &[u8]) -> Result<agreement::SharedSecret<A>, rustls::Error> {
        let uncompressed = self.group == rustls::NamedGroup::X25519 || peer.first() == Some(&4);
        if !uncompressed {
            return Err(rustls::PeerMisbehaved::InvalidKeyShare.into());
        }
        agreement::PublicKey::new(peer)
            .and_then(|peer| self.priv_key.agree(&peer))
            .map_err(|_| rustls::Error::from(rustls::PeerMisbehaved::InvalidKeyShare))
    }

    fn share(&self) -> &[u8] {
        self.priv_key.public_key().as_ref()
    }
}

impl<A: agreement::Algorithm> crypto::ActiveKeyExchange for Active<A> {
    fn complete(self: Box<Self>, peer: &[u8]) -> Result<crypto::SharedSecret, rustls::Error> {
        Ok(crypto::SharedSecret::from(self.agree(peer)?.as_ref()))
    }

    fn pub_key(&self) -> &[u8] {
        self.share()
    }

    fn ffdhe_group(&self) -> Option<FfdheGroup<'static>> {
        None
    }

    fn group(&self) -> rustls::NamedGroup {
        self.group
    }
}

#[cfg(test)]
mod tests {
    use std::vec;

    use rustls::NamedGroup;
    use rustls::ProtocolVersion;
    #[cfg(all(target_arch = "wasm32", target_os = "unknown"))]
    use wasm_bindgen_test::wasm_bindgen_test as test;

    use super::*;

    #[test]
    fn classical_groups() {
        check_classical::<agreement::X25519>(X25519, NamedGroup::X25519);
        check_classical::<agreement::EcdhP256>(SECP256R1, NamedGroup::secp256r1);
        check_classical::<agreement::EcdhP384>(SECP384R1, NamedGroup::secp384r1);
    }

    fn check_classical<A: agreement::Algorithm>(group: &dyn SupportedKxGroup, name: NamedGroup) {
        assert_eq!(group.name(), name);
        assert_eq!(group.ffdhe_group(), None);
        assert!(group.usable_for_version(ProtocolVersion::TLSv1_2));
        assert!(group.usable_for_version(ProtocolVersion::TLSv1_3));

        // A key exchange with an invalid peer public key should fail.
        let active = group.start().unwrap();
        assert_eq!(active.group(), name);
        assert!(active.complete(&[0u8]).is_err());

        // A key exchange with a valid peer public key should succeed.
        let active = group.start().unwrap();
        assert_eq!(active.ffdhe_group(), None);
        let peer = agreement::PrivateKey::<A>::generate().unwrap();
        assert!(active.complete(peer.public_key().as_ref()).is_ok());
    }

    /// The compressed and hybrid forms of an uncompressed point, with each
    /// tag. The one whose parity is right names the same point, which rind
    /// parses.
    fn other_forms(point: &[u8]) -> [vec::Vec<u8>; 4] {
        let x = &point[1..=point.len() / 2];
        [2, 3, 6, 7].map(|tag| match tag {
            2 | 3 => [&[tag], x].concat(),
            _ => [&[tag], &point[1..]].concat(),
        })
    }

    #[test]
    fn nist_groups_refuse_compressed_and_hybrid_points() {
        fn check<A: agreement::NistCurve>(
            classical: &dyn SupportedKxGroup,
            hybrid: &dyn SupportedKxGroup,
        ) {
            let invalid = rustls::Error::from(rustls::PeerMisbehaved::InvalidKeyShare);
            let key = agreement::PrivateKey::<A>::generate().unwrap();
            let point = key.public_key().as_ref();
            assert!(classical.start_and_complete(point).is_ok());

            // A client's hybrid share, and a server's reply to it.
            let client = hybrid.start().unwrap();
            let client_share = client.pub_key().to_vec();
            let server = hybrid.start_and_complete(&client_share).unwrap();
            let (server_point, ciphertext) = server.pub_key.split_at(point.len());
            let (client_point, encaps) = client_share.split_at(point.len());

            let forms = other_forms(point);
            let parsed = forms
                .iter()
                .filter(|form| agreement::PublicKey::<A>::new(form).is_ok());
            // Both compressed forms, and the hybrid one of the right parity.
            assert_eq!(parsed.count(), 3);
            for form in &forms {
                assert_eq!(
                    classical.start_and_complete(form).err(),
                    Some(invalid.clone())
                );
                let active = classical.start().unwrap();
                assert_eq!(active.complete(form).err(), Some(invalid.clone()));
                let active = hybrid.start().unwrap();
                let component = active.complete_hybrid_component(form);
                assert_eq!(component.err(), Some(invalid.clone()));
            }
            for form in other_forms(client_point) {
                let share = [&form, encaps].concat();
                assert_eq!(
                    hybrid.start_and_complete(&share).err(),
                    Some(invalid.clone())
                );
            }
            for form in other_forms(server_point) {
                let share = [&form, ciphertext].concat();
                let active = hybrid.start().unwrap();
                assert_eq!(active.complete(&share).err(), Some(invalid.clone()));
            }
            assert!(client.complete(&server.pub_key).is_ok());
        }
        check::<agreement::EcdhP256>(SECP256R1, SECP256R1MLKEM768);
        check::<agreement::EcdhP384>(SECP384R1, SECP384R1MLKEM1024);
    }

    #[test]
    fn hybrid_refuses_shares_of_the_wrong_length() {
        for (group, classical_len, client_pq_len, server_pq_len) in [
            (
                X25519MLKEM768,
                32,
                mlkem::MlKem768::ENCAPS_LEN,
                mlkem::MlKem768::CIPHERTEXT_LEN,
            ),
            (
                SECP256R1MLKEM768,
                65,
                mlkem::MlKem768::ENCAPS_LEN,
                mlkem::MlKem768::CIPHERTEXT_LEN,
            ),
            (SECP384R1MLKEM1024, 97, 1568, 1568),
        ] {
            let client_len = client_pq_len + classical_len;
            let server_len = server_pq_len + classical_len;
            assert_eq!(group.ffdhe_group(), None);
            let active = group.start().unwrap();
            assert_eq!(active.pub_key().len(), client_len);
            assert_eq!(active.ffdhe_group(), None);

            for len in [0, client_len - 1, client_len + 1] {
                assert!(group.start_and_complete(&vec![0; len]).is_err());
            }
            for len in [0, server_len - 1, server_len + 1] {
                let active = group.start().unwrap();
                assert!(active.complete(&vec![0; len]).is_err());
            }
        }
    }

    // X25519MLKEM768 puts ML-KEM first in its shares and secret. The other
    // hybrids put ECDH first, so each classical part sits where its layout says.
    #[test]
    fn hybrid_layouts() {
        for (group, classical, classical_len, post_quantum_first) in [
            (X25519MLKEM768, X25519, 32, true),
            (SECP256R1MLKEM768, SECP256R1, 65, false),
            (SECP384R1MLKEM1024, SECP384R1, 97, false),
        ] {
            let client = group.start().unwrap();
            let (classical_group, classical_share) = client.hybrid_component().unwrap();
            assert_eq!(classical_group, classical.name());
            let share = client.pub_key();
            let at = match post_quantum_first {
                true => share.len() - classical_len,
                false => 0,
            };
            assert_eq!(&share[at..at + classical_len], classical_share);
        }
    }
}
