#![cfg(all(target_arch = "wasm32", target_os = "unknown"))]

use wasm_bindgen_test::wasm_bindgen_test;

#[wasm_bindgen_test]
fn generated_certificate_uses_the_browser_clock() {
    let certificate = rind_str0m::default_provider()
        .dtls_provider
        .generate_certificate()
        .expect("browser clock should be available");
    assert!(!certificate.certificate.is_empty());
}
