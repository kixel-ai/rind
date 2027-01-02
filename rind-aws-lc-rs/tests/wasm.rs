#![cfg(target_family = "wasm")]

#[cfg(all(target_arch = "wasm32", target_os = "unknown"))]
use wasm_bindgen_test::wasm_bindgen_test as test;

#[test]
fn hmac_runs_in_the_browser() {
    let key = rind_aws_lc_rs::hmac::Key::new(rind_aws_lc_rs::hmac::HMAC_SHA256, b"key");
    assert_eq!(
        rind_aws_lc_rs::hmac::sign(&key, b"message").as_ref().len(),
        32
    );
}

#[test]
fn key_generation_and_signature_run_in_the_browser() {
    use rind_aws_lc_rs::signature::{
        ED25519, Ed25519KeyPair, KeyPair as _, VerificationAlgorithm as _,
    };

    let key = Ed25519KeyPair::generate().expect("Ed25519 key generation should work");
    let signature = key.sign(b"browser wasm");
    assert_eq!(signature.as_ref().len(), 64);
    ED25519
        .verify_sig(
            key.public_key().as_ref(),
            b"browser wasm",
            signature.as_ref(),
        )
        .expect("the generated signature should verify");
}

#[test]
fn aead_runs_in_the_browser() {
    use rind_aws_lc_rs::aead::{AES_128_GCM, Aad, LessSafeKey, Nonce, UnboundKey};

    let key = LessSafeKey::new(
        UnboundKey::new(&AES_128_GCM, &[7; 16]).expect("AES key setup should work"),
    );
    let nonce = Nonce::assume_unique_for_key([3; 12]);
    let mut message = b"browser wasm".to_vec();
    key.seal_in_place_append_tag(nonce, Aad::from(b"aad"), &mut message)
        .expect("AEAD sealing should work");
    let opened = key
        .open_in_place(
            Nonce::assume_unique_for_key([3; 12]),
            Aad::from(b"aad"),
            &mut message,
        )
        .expect("AEAD opening should work");
    assert_eq!(opened, b"browser wasm");
}

#[test]
fn kem_runs_in_the_browser() {
    use rind_aws_lc_rs::kem::{DecapsulationKey, ML_KEM_512};

    let decapsulation =
        DecapsulationKey::generate(&ML_KEM_512).expect("ML-KEM key generation should work");
    let encapsulation = decapsulation
        .encapsulation_key()
        .expect("encapsulation key derivation should work");
    let (ciphertext, sender) = encapsulation
        .encapsulate()
        .expect("encapsulation should work");
    let receiver = decapsulation
        .decapsulate(ciphertext)
        .expect("decapsulation should work");
    assert_eq!(sender.as_ref(), receiver.as_ref());
}
