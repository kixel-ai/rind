use boring_sys as b;

pub fn schedule(key: &[u8], decrypt: bool) -> b::AES_KEY {
    assert!(matches!(key.len(), 16 | 24 | 32));
    // Shorter keys leave trailing words of the fixed-size schedule unwritten.
    let mut out = std::mem::MaybeUninit::zeroed();
    let init = if decrypt {
        b::AES_set_decrypt_key
    } else {
        b::AES_set_encrypt_key
    };
    // SAFETY: the bit count describes key. On success every word is expanded or zero.
    unsafe {
        assert_eq!(
            init(key.as_ptr(), (key.len() * 8) as u32, out.as_mut_ptr()),
            0
        );
        out.assume_init()
    }
}
