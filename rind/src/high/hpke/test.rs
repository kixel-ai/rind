// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::*;

#[test]
fn post_quantum_public_key_outlives_detached_private_key() {
    for kem in [&ML_KEM_512, &ML_KEM_768, &ML_KEM_1024, &MLKEM768_X25519] {
        let (private, key) = kem.derive_pair(b"input").unwrap();
        let public = PublicKey {
            kem: low::ZeroableRef::new(kem),
            key,
        };
        drop(private);
        let recipient = PrivateKey::derive(kem, b"input").unwrap();
        assert_eq!(public.as_ref(), recipient.public_key().as_ref());
    }
}
