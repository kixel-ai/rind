use alloc::boxed::Box;

use crypto::SupportedKxGroup;
use rind::agreement;
use rustls::crypto;
use rustls::ffdhe_groups::FfdheGroup;

mod hybrid;
mod mlkem;

/// Key exchange with X25519.
pub static X25519: &dyn SupportedKxGroup = &X25519_GROUP;

static X25519_GROUP: KxGroup = KxGroup {
    name: rustls::NamedGroup::X25519,
    algorithm: &agreement::X25519,
};

/// Key exchange with ECDH on P-256, also known as secp256r1.
pub static SECP256R1: &dyn SupportedKxGroup = &SECP256R1_GROUP;

static SECP256R1_GROUP: KxGroup = KxGroup {
    name: rustls::NamedGroup::secp256r1,
    algorithm: &agreement::ECDH_P256,
};

/// Key exchange with ECDH on P-384, also known as secp384r1.
pub static SECP384R1: &dyn SupportedKxGroup = &SECP384R1_GROUP;

static SECP384R1_GROUP: KxGroup = KxGroup {
    name: rustls::NamedGroup::secp384r1,
    algorithm: &agreement::ECDH_P384,
};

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
struct KxGroup {
    name: rustls::NamedGroup,
    algorithm: &'static agreement::Algorithm,
}

impl KxGroup {
    fn generate(&self) -> Result<Active, rustls::Error> {
        let priv_key = agreement::PrivateKey::generate(self.algorithm)
            .or(Err(rustls::Error::from(crypto::GetRandomFailed)))?;
        Ok(Active {
            group: self.name,
            priv_key,
        })
    }
}

impl SupportedKxGroup for KxGroup {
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

struct Active {
    group: rustls::NamedGroup,
    priv_key: agreement::PrivateKey,
}

impl Active {
    /// The shared secret, by reference, so that a hybrid's key is wiped where
    /// it lies.
    fn agree(&self, peer: &[u8]) -> Result<agreement::SharedSecret, rustls::Error> {
        // TLS 1.3 sends a NIST point uncompressed (RFC 8446 section
        // 4.2.8.2), so the compressed and hybrid ones `PublicKey::new` also
        // takes are refused, as rustls's own providers refuse them, by their
        // tag before a compressed one costs a square root.
        let invalid = rustls::Error::from(rustls::PeerMisbehaved::InvalidKeyShare);
        let algorithm = self.priv_key.algorithm();
        if *algorithm != agreement::X25519 && peer.first() != Some(&0x04) {
            return Err(invalid);
        }
        agreement::PublicKey::new(algorithm, peer)
            .ok()
            .and_then(|parsed| self.priv_key.agree(&parsed).ok())
            .ok_or(invalid)
    }

    fn share(&self) -> &[u8] {
        self.priv_key.public_key().as_ref()
    }
}

impl crypto::ActiveKeyExchange for Active {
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
        for (group, name, algorithm) in [
            (X25519, NamedGroup::X25519, &agreement::X25519),
            (SECP256R1, NamedGroup::secp256r1, &agreement::ECDH_P256),
            (SECP384R1, NamedGroup::secp384r1, &agreement::ECDH_P384),
        ] {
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
            let peer = agreement::PrivateKey::generate(algorithm).unwrap();
            assert!(active.complete(peer.public_key().as_ref()).is_ok());
        }
    }

    /// A NIST share is taken uncompressed only, as rustls's own providers
    /// take it, though `agreement::PublicKey::new` also parses the others.
    #[test]
    fn refuses_compressed_and_hybrid_shares() {
        for (group, algorithm) in [
            (SECP256R1, &agreement::ECDH_P256),
            (SECP384R1, &agreement::ECDH_P384),
        ] {
            let peer = agreement::PrivateKey::generate(algorithm).unwrap();
            let point = peer.public_key().as_ref();
            let parity = point[point.len() - 1] & 1;
            let compressed = [&[2 | parity][..], &point[1..1 + point.len() / 2]].concat();
            let hybrid = [&[6 | parity][..], &point[1..]].concat();
            for share in [&compressed, &hybrid] {
                assert!(agreement::PublicKey::new(algorithm, share).is_ok());
                assert!(group.start().unwrap().complete(share).is_err());
            }
            assert!(group.start().unwrap().complete(point).is_ok());
        }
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
