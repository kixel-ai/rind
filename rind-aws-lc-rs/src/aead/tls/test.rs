use super::super::{AES_128_GCM, AES_256_GCM};
use super::*;

/// A message one byte too long is refused, and its nonce is used up, as
/// AWS-LC's `EVP_aead_aes_*_gcm_tls1*` do.
#[test]
fn too_long_uses_the_nonce() {
    const MAX: usize = (1 << 36) - 32;
    // The first nonce's sequence number is 0 in TLS 1.3, whatever its bytes.
    let nonce = |sequence: u8| Nonce([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, sequence]);
    for (algorithm, key) in [(&AES_128_GCM, &[7; 16][..]), (&AES_256_GCM, &[7; 32])] {
        for protocol in [TlsProtocolId::TLS12, TlsProtocolId::TLS13] {
            for (len, extra_len) in [(MAX + 1, 0), (MAX, 1), (0, MAX + 1), (usize::MAX, 1)] {
                let mut key = TlsRecordSealingKey::new(algorithm, protocol, key).unwrap();
                assert!(key.check(&nonce(0), len, extra_len).is_err());
                assert!(key.check(&nonce(0), 0, 0).is_err());
                assert!(key.check(&nonce(1), MAX, 0).is_ok());
                assert!(key.check(&nonce(2), len, extra_len).is_err());
                assert!(key.check(&nonce(2), 0, 0).is_err());
                assert!(key.check(&nonce(3), MAX - 1, 1).is_ok());
            }
        }
    }
}
