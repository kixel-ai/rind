use boring_sys as b;

pub struct Key(std::mem::MaybeUninit<b::EVP_AEAD_CTX>);
impl Drop for Key {
    fn drop(&mut self) {
        // SAFETY: this is the sole owner of the initialized context.
        unsafe { b::EVP_AEAD_CTX_cleanup(self.0.as_mut_ptr()) }
    }
}

impl Key {
    pub fn new(algorithm: unsafe extern "C" fn() -> *const b::EVP_AEAD, key: &[u8]) -> Self {
        // SAFETY: each caller passes a built-in AEAD accessor. Init copies key.
        let mut ctx = std::mem::MaybeUninit::uninit();
        // SAFETY: init writes the context and leaves cleanup to the owner.
        unsafe {
            assert_eq!(
                b::EVP_AEAD_CTX_init(
                    ctx.as_mut_ptr(),
                    algorithm(),
                    key.as_ptr(),
                    key.len(),
                    16,
                    std::ptr::null_mut()
                ),
                1
            );
        }
        Self(ctx)
    }

    pub fn seal(&self, nonce: &[u8], aad: &[u8], buf: &mut [u8]) -> [u8; 16] {
        let mut tag = [0; 16];
        let mut len = 0;
        // SAFETY: exact in-place aliasing is allowed. Tag has the configured size.
        unsafe {
            assert_eq!(
                b::EVP_AEAD_CTX_seal_scatter(
                    self.0.as_ptr(),
                    buf.as_mut_ptr(),
                    tag.as_mut_ptr(),
                    &mut len,
                    16,
                    nonce.as_ptr(),
                    nonce.len(),
                    buf.as_ptr(),
                    buf.len(),
                    std::ptr::null(),
                    0,
                    aad.as_ptr(),
                    aad.len()
                ),
                1
            );
        }
        tag
    }

    pub fn open(&self, nonce: &[u8], aad: &[u8], buf: &mut [u8], tag: &[u8; 16]) {
        // SAFETY: exact in-place aliasing is allowed. Tag and AAD are disjoint.
        unsafe {
            assert_eq!(
                b::EVP_AEAD_CTX_open_gather(
                    self.0.as_ptr(),
                    buf.as_mut_ptr(),
                    nonce.as_ptr(),
                    nonce.len(),
                    buf.as_ptr(),
                    buf.len(),
                    tag.as_ptr(),
                    16,
                    aad.as_ptr(),
                    aad.len()
                ),
                1
            );
        }
    }
}
