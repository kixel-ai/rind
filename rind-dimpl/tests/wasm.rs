#![cfg(target_family = "wasm")]

use dimpl::crypto::{Aad, Buf, NamedGroup, Nonce, TmpBuf};
#[cfg(all(target_arch = "wasm32", target_os = "unknown"))]
use wasm_bindgen_test::wasm_bindgen_test as test;

#[test]
fn default_provider_has_wasm_suites() {
    let provider = rind_dimpl::default_provider();
    assert!(!provider.kx_groups.is_empty());
    assert!(!provider.cipher_suites.is_empty());
}

#[test]
fn provider_round_trips_random_aead_and_key_exchange() {
    let provider = rind_dimpl::default_provider();

    let mut random = [0; 32];
    provider.secure_random.fill(&mut random).unwrap();
    assert!(random.iter().any(|&byte| byte != 0));

    let suite = &provider.dtls13_cipher_suites[0];
    let mut cipher = suite.create_cipher(&vec![7; suite.key_len()]).unwrap();
    let nonce = Nonce([3; 12]);
    let mut record = Buf::new();
    record.extend_from_slice(b"wasm adapter");
    cipher
        .encrypt(&mut record, Aad(Default::default()), nonce)
        .unwrap();
    let mut opened = record.to_vec();
    let mut opened = TmpBuf::new(&mut opened);
    cipher
        .decrypt(&mut opened, Aad(Default::default()), nonce)
        .unwrap();
    assert_eq!(opened.as_ref(), b"wasm adapter");

    let group = provider
        .kx_groups
        .iter()
        .find(|group| group.name() == NamedGroup::X25519)
        .unwrap();
    let first = group.start_exchange(Buf::new()).unwrap();
    let second = group.start_exchange(Buf::new()).unwrap();
    let first_public = first.pub_key().to_vec();
    let second_public = second.pub_key().to_vec();
    let mut first_secret = Buf::new();
    let mut second_secret = Buf::new();
    first.complete(&second_public, &mut first_secret).unwrap();
    second.complete(&first_public, &mut second_secret).unwrap();
    assert_eq!(first_secret.as_ref(), second_secret.as_ref());
}

#[test]
fn provider_refuses_short_and_altered_records() {
    let provider = rind_dimpl::default_provider();
    for suite in provider.dtls13_cipher_suites {
        let key = vec![7; suite.key_len()];
        let nonce = Nonce([1; 12]);
        let mut cipher = suite.create_cipher(&key).unwrap();
        let mut record = Buf::new();
        record.extend_from_slice(b"record");
        cipher
            .encrypt(&mut record, Aad(Default::default()), nonce)
            .unwrap();

        for index in [0, record.len() - 1] {
            let mut altered = record.to_vec();
            altered[index] ^= 1;
            let mut altered = TmpBuf::new(&mut altered);
            assert!(
                cipher
                    .decrypt(&mut altered, Aad(Default::default()), nonce)
                    .is_err()
            );
        }

        let mut short = [0; 15];
        let mut short = TmpBuf::new(&mut short);
        assert!(
            cipher
                .decrypt(&mut short, Aad(Default::default()), nonce)
                .is_err()
        );
    }
}

#[test]
fn provider_refuses_invalid_key_shares() {
    let provider = rind_dimpl::default_provider();
    for (group, peer) in [
        (NamedGroup::X25519, &[0; 32][..]),
        (NamedGroup::X25519, &[9; 31][..]),
        (NamedGroup::Secp256r1, &[0x04; 65][..]),
        (NamedGroup::Secp384r1, &[0x04; 97][..]),
    ] {
        let group = provider
            .kx_groups
            .iter()
            .find(|candidate| candidate.name() == group)
            .unwrap();
        let exchange = group.start_exchange(Buf::new()).unwrap();
        assert!(exchange.complete(peer, &mut Buf::new()).is_err());
    }
}
