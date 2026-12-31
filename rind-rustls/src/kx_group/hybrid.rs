use alloc::boxed::Box;
use alloc::vec::Vec;

use rind::{agreement, kem};
use rustls::crypto::{ActiveKeyExchange, CompletedKeyExchange, SharedSecret, SupportedKxGroup};
use rustls::ffdhe_groups::FfdheGroup;
use rustls::{Error, NamedGroup, PeerMisbehaved, ProtocolVersion};

use super::KxGroup;
use super::mlkem;

/// A hybrid key exchange, which concatenates its parts' shares and secrets.
#[derive(Debug)]
pub(super) struct Hybrid<C: agreement::Algorithm + 'static, A: kem::Algorithm + 'static> {
    pub(super) classical: &'static KxGroup<C>,
    pub(super) post_quantum: &'static mlkem::MlKem<A>,
    pub(super) name: NamedGroup,
    pub(super) layout: Layout,
}

/// Where each part sits in a hybrid's shares and secret.
#[derive(Clone, Copy, Debug)]
pub(super) struct Layout {
    pub(super) classical_share_len: usize,
    pub(super) post_quantum_client_share_len: usize,
    pub(super) post_quantum_server_share_len: usize,
    /// X25519MLKEM768 puts the post-quantum part first; SECP256R1MLKEM768 the classical one.
    pub(super) post_quantum_first: bool,
}

impl Layout {
    /// Splits a received share into its post-quantum and classical parts,
    /// refusing any other length.
    fn split(self, share: &[u8], post_quantum_len: usize) -> Result<(&[u8], &[u8]), Error> {
        if share.len().checked_sub(post_quantum_len) != Some(self.classical_share_len) {
            return Err(INVALID_KEY_SHARE);
        }
        Ok(match self.post_quantum_first {
            true => share.split_at(post_quantum_len),
            false => {
                let (classical, post_quantum) = share.split_at(self.classical_share_len);
                (post_quantum, classical)
            }
        })
    }

    fn concat(self, post_quantum: &[u8], classical: &[u8]) -> Vec<u8> {
        match self.post_quantum_first {
            true => [post_quantum, classical].concat(),
            false => [classical, post_quantum].concat(),
        }
    }
}

impl<C: agreement::Algorithm + 'static, A: kem::Algorithm + 'static> SupportedKxGroup
    for Hybrid<C, A>
{
    fn start(&self) -> Result<Box<dyn ActiveKeyExchange>, Error> {
        let classical = self.classical.generate()?;
        let post_quantum = self.post_quantum.generate()?;
        let combined_pub_key = self.layout.concat(post_quantum.share(), classical.share());

        Ok(Box::new(ActiveHybrid {
            classical,
            post_quantum,
            name: self.name,
            layout: self.layout,
            combined_pub_key,
        }))
    }

    fn start_and_complete(&self, client_share: &[u8]) -> Result<CompletedKeyExchange, Error> {
        let (post_quantum_share, classical_share) = self
            .layout
            .split(client_share, self.layout.post_quantum_client_share_len)?;

        let classical = self.classical.generate()?;
        let cl = classical.agree(classical_share)?;
        let (ciphertext, pq) = mlkem::MlKem::<A>::encapsulate(post_quantum_share)?;

        Ok(CompletedKeyExchange {
            group: self.name,
            pub_key: self.layout.concat(ciphertext.as_ref(), classical.share()),
            secret: SharedSecret::from(self.layout.concat(pq.as_ref(), cl.as_ref())),
        })
    }

    fn ffdhe_group(&self) -> Option<FfdheGroup<'static>> {
        None
    }

    fn name(&self) -> NamedGroup {
        self.name
    }

    fn usable_for_version(&self, version: ProtocolVersion) -> bool {
        version == ProtocolVersion::TLSv1_3
    }
}

/// Both parts' private keys lie in the one box. Completing it borrows them, so
/// they are wiped there when the box drops, not moved out and left behind.
struct ActiveHybrid<C: agreement::Algorithm, A: kem::Algorithm> {
    classical: super::Active<C>,
    post_quantum: mlkem::Active<A>,
    name: NamedGroup,
    layout: Layout,
    combined_pub_key: Vec<u8>,
}

impl<C: agreement::Algorithm, A: kem::Algorithm> ActiveKeyExchange for ActiveHybrid<C, A> {
    fn complete(self: Box<Self>, peer_pub_key: &[u8]) -> Result<SharedSecret, Error> {
        let (post_quantum_share, classical_share) = self
            .layout
            .split(peer_pub_key, self.layout.post_quantum_server_share_len)?;

        let cl = self.classical.agree(classical_share)?;
        let pq = self.post_quantum.decapsulate(post_quantum_share)?;

        Ok(SharedSecret::from(
            self.layout.concat(pq.as_ref(), cl.as_ref()),
        ))
    }

    /// Allow the classical computation to be offered and selected separately.
    fn hybrid_component(&self) -> Option<(NamedGroup, &[u8])> {
        Some((self.classical.group, self.classical.share()))
    }

    fn complete_hybrid_component(
        self: Box<Self>,
        peer_pub_key: &[u8],
    ) -> Result<SharedSecret, Error> {
        Ok(SharedSecret::from(
            self.classical.agree(peer_pub_key)?.as_ref(),
        ))
    }

    fn pub_key(&self) -> &[u8] {
        &self.combined_pub_key
    }

    fn ffdhe_group(&self) -> Option<FfdheGroup<'static>> {
        None
    }

    fn group(&self) -> NamedGroup {
        self.name
    }
}

const INVALID_KEY_SHARE: Error = Error::PeerMisbehaved(PeerMisbehaved::InvalidKeyShare);
