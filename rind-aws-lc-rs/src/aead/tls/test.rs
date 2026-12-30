use super::super::{AES_128_GCM, AES_256_GCM};
use super::*;

const MAX_PLAINTEXT: usize = (1 << 36) - 32;

fn nonce(sequence: u8) -> Nonce {
    Nonce([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, sequence])
}

/// A message one byte too long is refused, and its nonce is used up, as
/// AWS-LC's `EVP_aead_aes_*_gcm_tls1*` do.
#[test]
fn too_long_uses_the_nonce() {
    // The first nonce's sequence number is 0 in TLS 1.3, whatever its bytes.
    for (algorithm, key) in [(&AES_128_GCM, &[7; 16][..]), (&AES_256_GCM, &[7; 32])] {
        for protocol in [TlsProtocolId::TLS12, TlsProtocolId::TLS13] {
            for (len, extra_len) in [
                (MAX_PLAINTEXT + 1, 0),
                (MAX_PLAINTEXT, 1),
                (0, MAX_PLAINTEXT + 1),
                (usize::MAX, 1),
            ] {
                let mut key = TlsRecordSealingKey::new(algorithm, protocol, key).unwrap();
                assert!(key.check(&nonce(0), len, extra_len).is_err());
                assert!(key.check(&nonce(0), 0, 0).is_err());
                assert!(key.check(&nonce(1), MAX_PLAINTEXT, 0).is_ok());
                assert!(key.check(&nonce(2), len, extra_len).is_err());
                assert!(key.check(&nonce(2), 0, 0).is_err());
                assert!(key.check(&nonce(3), MAX_PLAINTEXT - 1, 1).is_ok());
            }
        }
    }
}

#[cfg(feature = "alloc")]
#[test]
fn refused_append_length_preserves_output_and_uses_the_nonce() {
    use super::super::append_sealed;

    let plaintext = b"record";
    let extra = b"tail";
    for (algorithm, key_bytes) in [(&AES_128_GCM, &[7; 16][..]), (&AES_256_GCM, &[7; 32])] {
        for protocol in [TlsProtocolId::TLS12, TlsProtocolId::TLS13] {
            let mut key = TlsRecordSealingKey::new(algorithm, protocol, key_bytes).unwrap();
            let mut out = b"prefix".to_vec();
            let result = append_sealed(plaintext, extra, &mut out, Aad::from(&[][..]), || {
                // Exercise the TLS limit check by length with small buffers.
                let nonce = nonce(0);
                key.check(&nonce, MAX_PLAINTEXT, 1)?;
                Ok((&key.key, nonce))
            });
            assert!(result.is_err());
            assert_eq!(out.as_slice(), b"prefix");
            assert!(
                key.seal_out_of_place_append(nonce(0), Aad::empty(), plaintext, extra, &mut out)
                    .is_err(),
                "a length error consumes the nonce"
            );
            assert_eq!(out.as_slice(), b"prefix");
            key.seal_out_of_place_append(nonce(1), Aad::empty(), plaintext, extra, &mut out)
                .expect("the next nonce can append a record");
            assert!(out.starts_with(b"prefix"));
            assert_eq!(
                out.len(),
                b"prefix".len() + plaintext.len() + extra.len() + algorithm.tag_len()
            );
        }
    }
}
