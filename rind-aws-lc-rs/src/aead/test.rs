use super::*;

/// The longest message, split anywhere, and one byte more.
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
