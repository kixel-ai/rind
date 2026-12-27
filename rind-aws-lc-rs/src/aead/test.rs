use super::*;

/// The longest message, split anywhere, and one byte more.
#[cfg(target_pointer_width = "64")]
#[test]
fn takes_message() {
    for (algorithm, max) in [
        (&AES_128_GCM, (1 << 36) - 32),
        (&AES_192_GCM, (1 << 36) - 32),
        (&AES_256_GCM, (1 << 36) - 32),
        (&CHACHA20_POLY1305, (1 << 38) - 64),
    ] {
        for extra_len in [0, 1, max] {
            assert!(algorithm.takes_message(max - extra_len, extra_len));
            assert!(!algorithm.takes_message(max - extra_len + 1, extra_len));
        }
        assert!(!algorithm.takes_message(usize::MAX, 1));
    }
}

// Simulate a refused seal without allocating a message past the counter limit.
#[test]
fn failed_seal_clears_outputs() {
    let mut message = *b"plaintext";
    let refused = Err::<Tag, _>(error::Unspecified);
    assert!(zero_on_error(refused, [&mut message]).is_err());
    assert_eq!(message, [0; 9]);

    for extra_len in [0, 1] {
        let mut ciphertext = *b"plaintext";
        let mut tail = alloc::vec![0x55; extra_len + TAG_LEN];
        let refused = Err::<(), _>(error::Unspecified);
        assert!(zero_on_error(refused, [&mut ciphertext, &mut tail]).is_err());
        assert_eq!(ciphertext, [0; 9]);
        assert!(tail.iter().all(|&byte| byte == 0));
    }
}
