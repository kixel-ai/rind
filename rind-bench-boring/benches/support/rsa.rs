use std::ptr::null_mut;

use boring_sys as b;

pub struct Key(pub *mut b::RSA);
impl Key {
    pub fn check_public(&self, expected: &rind::rsa::PublicKey) {
        let mut buf = null_mut();
        let mut len = 0;
        // SAFETY: serialization returns a fresh allocation of len bytes, read
        // before releasing it with the matching allocator.
        unsafe {
            assert_eq!(b::RSA_public_key_to_bytes(&mut buf, &mut len, self.0), 1);
            assert_eq!(std::slice::from_raw_parts(buf, len), expected.as_ref());
            b::OPENSSL_free(buf.cast());
        }
    }
}
impl Drop for Key {
    fn drop(&mut self) {
        // SAFETY: one owned reference from the parser or generator.
        unsafe { b::RSA_free(self.0) }
    }
}

pub fn parse(der: &[u8], private: bool) -> Key {
    let mut cbs = b::CBS {
        data: der.as_ptr(),
        len: der.len(),
    };
    // SAFETY: input is borrowed during parsing. get1 retains its own reference.
    unsafe {
        let p = if private {
            b::EVP_parse_private_key(&mut cbs)
        } else {
            b::EVP_parse_public_key(&mut cbs)
        };
        assert!(!p.is_null());
        let key = b::EVP_PKEY_get1_RSA(p);
        b::EVP_PKEY_free(p);
        assert!(!key.is_null());
        Key(key)
    }
}
pub fn digest(msg: &[u8]) -> [u8; 32] {
    let mut out = [0; 32];
    // SAFETY: msg is live and out holds SHA-256's 32 bytes.
    unsafe { assert!(!b::SHA256(msg.as_ptr(), msg.len(), out.as_mut_ptr()).is_null()) }
    out
}
pub struct Oaep(*mut b::EVP_PKEY_CTX);
impl Drop for Oaep {
    fn drop(&mut self) {
        // SAFETY: sole owner of the context.
        unsafe { b::EVP_PKEY_CTX_free(self.0) }
    }
}
pub const DER: &[u8] = include_bytes!("../../../rind/src/high/rsa/rsa2048.pkcs8.der");
impl Oaep {
    pub fn new(der: &[u8], decrypt: bool) -> Self {
        let mut cbs = b::CBS {
            data: der.as_ptr(),
            len: der.len(),
        };
        // SAFETY: the context retains a key reference and all constructors are checked.
        unsafe {
            let p = b::EVP_parse_private_key(&mut cbs);
            assert!(!p.is_null());
            let ctx = b::EVP_PKEY_CTX_new(p, null_mut());
            assert!(!ctx.is_null());
            b::EVP_PKEY_free(p);
            let init = if decrypt {
                b::EVP_PKEY_decrypt_init
            } else {
                b::EVP_PKEY_encrypt_init
            };
            assert_eq!(init(ctx), 1);
            assert_eq!(
                b::EVP_PKEY_CTX_set_rsa_padding(ctx, b::RSA_PKCS1_OAEP_PADDING),
                1
            );
            assert_eq!(b::EVP_PKEY_CTX_set_rsa_oaep_md(ctx, b::EVP_sha256()), 1);
            assert_eq!(b::EVP_PKEY_CTX_set_rsa_mgf1_md(ctx, b::EVP_sha256()), 1);
            Self(ctx)
        }
    }
    pub fn run<const N: usize>(&mut self, input: &[u8], decrypt: bool) -> ([u8; N], usize) {
        let mut out = [0; N];
        let mut len = out.len();
        let f = if decrypt {
            b::EVP_PKEY_decrypt
        } else {
            b::EVP_PKEY_encrypt
        };
        // SAFETY: EVP checks the supplied output capacity before writing.
        unsafe {
            assert_eq!(
                f(
                    self.0,
                    out.as_mut_ptr(),
                    &mut len,
                    input.as_ptr(),
                    input.len()
                ),
                1
            )
        }
        (out, len)
    }
}
