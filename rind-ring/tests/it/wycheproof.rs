//! rind-ring builds HKDF on rind's HMAC, as ring does, for every hash ring
//! offers; ring's own vectors cover only SHA-256.

use rind_ring::{error, hkdf};
use rind_test_support::vectors::{ExpectedResult, wycheproof};
use serde::Deserialize;

#[derive(Deserialize)]
struct Test {
    #[serde(rename = "tcId")]
    id: usize,
    #[serde(with = "hex::serde")]
    ikm: Vec<u8>,
    #[serde(with = "hex::serde")]
    salt: Vec<u8>,
    #[serde(with = "hex::serde")]
    info: Vec<u8>,
    size: usize,
    #[serde(with = "hex::serde")]
    okm: Vec<u8>,
    result: ExpectedResult,
}

#[test]
fn hkdf() {
    for (file, algorithm) in [
        ("hkdf_sha1_test.json", hkdf::HKDF_SHA1_FOR_LEGACY_USE_ONLY),
        ("hkdf_sha256_test.json", hkdf::HKDF_SHA256),
        ("hkdf_sha384_test.json", hkdf::HKDF_SHA384),
        ("hkdf_sha512_test.json", hkdf::HKDF_SHA512),
    ] {
        for test in wycheproof::<Test>(file) {
            let prk = hkdf::Salt::new(algorithm, &test.salt).extract(&test.ikm);
            let info = [test.info.as_slice()];
            let mut okm = vec![0u8; test.size];
            let result = prk
                .expand(&info, OutputLen(test.size))
                .and_then(|okm_| okm_.fill(&mut okm));

            match (test.result, result) {
                (ExpectedResult::Valid, Ok(())) => assert_eq!(okm, test.okm, "{file} {}", test.id),
                // Past 255 hash outputs, which `expand` refuses.
                (ExpectedResult::Invalid, Err(error::Unspecified)) => {}
                (expected, result) => {
                    panic!("{file} {}: expected {expected:?}, got {result:?}", test.id)
                }
            }
        }
    }
}

/// A caller's own key type, which ring lets any crate define.
struct OutputLen(usize);

impl hkdf::KeyType for OutputLen {
    fn len(&self) -> usize {
        self.0
    }
}
