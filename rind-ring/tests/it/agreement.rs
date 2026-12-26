//! ring takes a peer's point only uncompressed, which rind-ring keeps though
//! rind also takes it compressed, or hybrid.

use rind_ring::{agreement, rand};

#[test]
fn peer_public_key_forms() {
    let rng = rand::SystemRandom::new();
    for algorithm in [&agreement::ECDH_P256, &agreement::ECDH_P384] {
        let peer = agreement::EphemeralPrivateKey::generate(algorithm, &rng).unwrap();
        let point = peer.compute_public_key().unwrap();
        let point = point.as_ref();
        let parity = point[point.len() - 1] & 1;
        let compressed = [&[2 | parity][..], &point[1..1 + point.len() / 2]].concat();
        let hybrid = [&[6 | parity][..], &point[1..]].concat();
        for (public_key, ok) in [(point, true), (&compressed, false), (&hybrid, false)] {
            let key = agreement::EphemeralPrivateKey::generate(algorithm, &rng).unwrap();
            let peer = agreement::UnparsedPublicKey::new(algorithm, public_key);
            assert_eq!(agreement::agree_ephemeral(key, &peer, |_| ()).is_ok(), ok);
        }
    }
}
