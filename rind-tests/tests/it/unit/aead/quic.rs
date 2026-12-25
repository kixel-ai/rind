// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use rind::aead::quic::*;

#[test]
fn key_length_must_match_algorithm() {
    let key = [0u8; 33];
    for algorithm in [&AES_128, &AES_256, &CHACHA20] {
        for len in 0..=key.len() {
            assert_eq!(
                HeaderProtectionKey::new(algorithm, &key[..len]).is_ok(),
                len == algorithm.key_len(),
                "{algorithm:?} len {len}"
            );
        }
    }
}

#[test]
fn rfc9001() {
    // Appendices A.2 and A.3 (AES-128) and A.5 (ChaCha20).
    for (algorithm, key, sample, mask) in [
        (
            &AES_128,
            "9f50449e04a0e810283a1e9933adedd2",
            "d1b1c98dd7689fb8ec11d242b123dc9b",
            "437b9aec36",
        ),
        (
            &AES_128,
            "c206b8d9b9f0f37644430b490eeaa314",
            "2cd0991cd25b0aac406a5816b6394100",
            "2ec0d8356a",
        ),
        (
            &CHACHA20,
            "25a282b9e82f06f21f488917a4fc8f1b73573685608597d0efcb076b0ab7a7a4",
            "5e5cd55c41f69080575d7999c25a5bfb",
            "aefefe7d03",
        ),
    ] {
        let key = HeaderProtectionKey::new(algorithm, &hex::decode(key).unwrap()).unwrap();
        let sample = hex::decode(sample).unwrap().try_into().unwrap();
        assert_eq!(hex::encode(key.mask(&sample)), mask);
    }
}

#[test]
fn algorithms_are_distinct() {
    crate::unit::assert_distinct(&[&AES_128, &AES_256, &CHACHA20]);
}
