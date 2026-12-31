use jsonwebtoken::{Algorithm, EncodingKey};
#[cfg(all(target_arch = "wasm32", target_os = "unknown"))]
use wasm_bindgen_test::wasm_bindgen_test;

#[cfg_attr(all(target_arch = "wasm32", target_os = "unknown"), wasm_bindgen_test)]
#[test]
fn hmac_signs_without_a_reference_provider() {
    let key = EncodingKey::from_secret(b"portable test key").unwrap();
    let signer =
        (rind_jsonwebtoken::DEFAULT_PROVIDER.signer_factory)(&Algorithm::HS256, &key).unwrap();
    let signature = signer.try_sign(b"message").unwrap();
    assert_eq!(signature.len(), 32);
}
