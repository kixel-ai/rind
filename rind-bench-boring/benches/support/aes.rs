use boring_sys as b;

pub struct Key(b::AES_KEY);

impl Drop for Key {
    fn drop(&mut self) {
        // SAFETY: the key schedule is fully owned by this guard.
        unsafe { b::OPENSSL_cleanse((&raw mut self.0).cast(), std::mem::size_of::<b::AES_KEY>()) }
    }
}

impl std::ops::Deref for Key {
    type Target = b::AES_KEY;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

pub fn schedule(key: &[u8], decrypt: bool) -> Key {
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
        Key(out.assume_init())
    }
}
