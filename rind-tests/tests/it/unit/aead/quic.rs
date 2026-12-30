// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use rind::aead::{Aes128Gcm, ChaCha20Poly1305, quic::*};

#[test]
fn rfc9001() {
    fn check<A: QuicAlgorithm<KeyBytes: TryFrom<Vec<u8>>>>(key: &str, sample: &str, mask: &str) {
        let key = A::KeyBytes::try_from(hex::decode(key).unwrap());
        let key = HeaderProtectionKey::<A>::new(&key.ok().unwrap());
        let sample = hex::decode(sample).unwrap().try_into().unwrap();
        assert_eq!(hex::encode(key.mask(&sample)), mask);
    }
    // Appendices A.2 and A.3 (AES-128) and A.5 (ChaCha20).
    check::<Aes128Gcm>(
        "9f50449e04a0e810283a1e9933adedd2",
        "d1b1c98dd7689fb8ec11d242b123dc9b",
        "437b9aec36",
    );
    check::<Aes128Gcm>(
        "c206b8d9b9f0f37644430b490eeaa314",
        "2cd0991cd25b0aac406a5816b6394100",
        "2ec0d8356a",
    );
    check::<ChaCha20Poly1305>(
        "25a282b9e82f06f21f488917a4fc8f1b73573685608597d0efcb076b0ab7a7a4",
        "5e5cd55c41f69080575d7999c25a5bfb",
        "aefefe7d03",
    );
}
