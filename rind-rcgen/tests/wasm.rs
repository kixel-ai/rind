#![cfg(all(target_arch = "wasm32", target_os = "unknown"))]

use rcgen::PublicKeyData;
use wasm_bindgen_test::wasm_bindgen_test;

#[wasm_bindgen_test]
fn generates_a_key_in_the_browser() {
    let key = rind_rcgen::KeyPair::generate_for(&rcgen::PKCS_ECDSA_P256_SHA256)
        .expect("key generation should work");
    assert!(!key.der_bytes().is_empty());
}
