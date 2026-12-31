use object_store::client::{DigestAlgorithm, SigningAlgorithm};
#[cfg(all(target_arch = "wasm32", target_os = "unknown"))]
use wasm_bindgen_test::wasm_bindgen_test;

#[cfg_attr(all(target_arch = "wasm32", target_os = "unknown"), wasm_bindgen_test)]
#[test]
fn digest_and_hmac_run_without_a_reference_provider() {
    let provider = rind_object_store::default_provider();
    let mut digest = provider.digest(DigestAlgorithm::Sha256).unwrap();
    digest.update(b"message");
    assert_eq!(
        digest.finish().unwrap(),
        hex::decode("ab530a13e45914982b79f9b7e3fba994cfd1f3fb22f71cea1afbf02b460c6d1d").unwrap()
    );

    let mut hmac = provider.hmac(DigestAlgorithm::Sha256, b"key").unwrap();
    hmac.update(b"message");
    assert_eq!(
        hmac.finish().unwrap(),
        hex::decode("6e9ef29b75fffc5b7abae527d58fdadb2fe42e7219011976917343065f58ed4a").unwrap()
    );

    let signer = provider
        .sign(
            SigningAlgorithm::RS256,
            include_bytes!("../data/rsa2048.pkcs8.pem"),
        )
        .unwrap();
    let signature = signer.sign(b"message").unwrap();
    assert_eq!(
        signature,
        hex::decode(concat!(
            "765ded073acabfda7dfa78c90f2708f1892cbf5b014998deaf80d8f908214b02",
            "2a31c2782ad38740cf12d3a69f8cc38694a01441a5c888e9288fc23e897ccff8",
            "4f9b6359a36b4ee7a31fa425cdaf03c93bdda5b180b86c69321bc3e6a115050",
            "4fd71acc752611169555a8ca1eeeaa3d31e385e3248dd0bc622a70bc8849714e",
            "1344fcd310c76bd6daeb180d531a02fb5f4522df41f0ca5ddc9c6fd77fcd773",
            "097609341e5a9010610dfce79d8bd7a1cafdaed323faf8f1e1300bfa9eb13df3",
            "a35ce5c2572d89f32dea089514ce09896fbbfaf6f78bc49b35cf5b3c524b37c804",
            "e248077dde88382cf71aee220c9d746088b4822c1c00b684447ca8befb019d57"
        ))
        .unwrap()
    );

    let malformed = b"-----BEGIN PRIVATE KEY-----\nnot base64\n-----END PRIVATE KEY-----\n";
    assert!(provider.sign(SigningAlgorithm::RS256, malformed).is_err());
}
