// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::*;

// Valgrind hides SHA3. Exercise the same row schedule directly with secret
// noise, and compare its cached transpose against decoding the public key.
#[test]
fn interleaved_keygen() {
    let sigma = low::ct::into_secret([0x5a; 32]);
    let (ek, _) = DecapKey::<MlKem768>::kpke_keygen_interleaved(&[0xa5; 32], &sigma);
    let mut hash = sha3::Sha3_256Context::new();
    hash.update(ek.as_bytes());
    assert!(ek.hashed);
    assert_eq!(ek.h_ek, hash.finish());
    let cached = ek.decoded.as_ref().unwrap();
    let decoded = Decoded::<MlKem768>::new(ek.as_bytes());
    for (a, b) in cached
        .transpose_a_hat
        .0
        .iter()
        .zip(&decoded.transpose_a_hat.0)
    {
        assert_eq!(a.0, b.0);
    }
}
