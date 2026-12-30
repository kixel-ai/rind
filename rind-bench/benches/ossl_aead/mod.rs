//! One fetched OpenSSL 3 cipher context per key and direction.

use std::ffi::{CStr, c_int};
use std::ptr;

use openssl_sys::*;
use rind_bench_common::{Aead, NONCE};

use super::ossl_evp::{check, check_ptr};

unsafe extern "C" {
    fn EVP_EncryptInit_ex2(
        ctx: *mut EVP_CIPHER_CTX,
        cipher: *const EVP_CIPHER,
        key: *const u8,
        iv: *const u8,
        params: *const OSSL_PARAM,
    ) -> c_int;
    fn EVP_DecryptInit_ex2(
        ctx: *mut EVP_CIPHER_CTX,
        cipher: *const EVP_CIPHER,
        key: *const u8,
        iv: *const u8,
        params: *const OSSL_PARAM,
    ) -> c_int;
}

pub type Sealer = Cipher<true>;
pub type Opener = Cipher<false>;
pub struct Cipher<const SEAL: bool>(*mut EVP_CIPHER_CTX);

impl<const SEAL: bool> Cipher<SEAL> {
    fn new(name: &CStr, key: &[u8]) -> Self {
        openssl::init();
        // SAFETY: Only the three fixed AEADs below reach this constructor.
        // Init retains its own cipher reference and consumes the checked key.
        unsafe {
            let cipher = check_ptr(
                EVP_CIPHER_fetch(ptr::null_mut(), name.as_ptr(), ptr::null()),
                "EVP_CIPHER_fetch",
            );
            assert_eq!(EVP_CIPHER_key_length(cipher) as usize, key.len());
            let ctx = Self(check_ptr(EVP_CIPHER_CTX_new(), "EVP_CIPHER_CTX_new"));
            let init = if SEAL {
                EVP_EncryptInit_ex2
            } else {
                EVP_DecryptInit_ex2
            };
            let rc = init(ctx.0, cipher, key.as_ptr(), ptr::null(), ptr::null());
            EVP_CIPHER_free(cipher);
            check(rc, "cipher key init");
            ctx
        }
    }

    fn apply(&mut self, nonce: &[u8; 12], aad: &[u8], buf: &mut [u8], tag: &mut [u8; 16]) {
        let init = if SEAL {
            EVP_EncryptInit_ex2
        } else {
            EVP_DecryptInit_ex2
        };
        let update = if SEAL {
            EVP_EncryptUpdate
        } else {
            EVP_DecryptUpdate
        };
        let finish = if SEAL {
            EVP_EncryptFinal_ex
        } else {
            EVP_DecryptFinal_ex
        };
        let mut len = 0;
        let mut last = [0u8; 16];
        let data = buf.as_mut_ptr();
        // SAFETY: GCM and ChaCha20-Poly1305 take 12-byte nonces, support
        // exact in-place updates, and emit no buffered bytes on finalization.
        unsafe {
            check(
                init(
                    self.0,
                    ptr::null(),
                    ptr::null(),
                    nonce.as_ptr(),
                    ptr::null(),
                ),
                "nonce",
            );
            if !SEAL {
                check(
                    EVP_CIPHER_CTX_ctrl(self.0, EVP_CTRL_GCM_SET_TAG, 16, tag.as_mut_ptr().cast()),
                    "set tag",
                );
            }
            check(
                update(
                    self.0,
                    ptr::null_mut(),
                    &mut len,
                    aad.as_ptr(),
                    aad.len().try_into().unwrap(),
                ),
                "AAD",
            );
            check(
                update(self.0, data, &mut len, data, buf.len().try_into().unwrap()),
                "payload",
            );
            assert_eq!(len as usize, buf.len());
            check(finish(self.0, last.as_mut_ptr(), &mut len), "final");
            assert_eq!(len, 0);
            if SEAL {
                check(
                    EVP_CIPHER_CTX_ctrl(self.0, EVP_CTRL_GCM_GET_TAG, 16, tag.as_mut_ptr().cast()),
                    "get tag",
                );
            }
        }
    }
}

impl Sealer {
    pub fn seal(&mut self, nonce: &[u8; 12], aad: &[u8], buf: &mut [u8]) -> [u8; 16] {
        let mut tag = [0; 16];
        self.apply(nonce, aad, buf, &mut tag);
        tag
    }
}
impl Opener {
    pub fn open(&mut self, nonce: &[u8; 12], aad: &[u8], tag: &mut [u8; 16], buf: &mut [u8]) {
        self.apply(nonce, aad, buf, tag);
    }
}

impl<const SEAL: bool> Drop for Cipher<SEAL> {
    fn drop(&mut self) {
        // SAFETY: this is the unique owner of the context.
        unsafe { EVP_CIPHER_CTX_free(self.0) }
    }
}

/// rind's algorithm, with OpenSSL's name for it.
pub trait Named: rind::aead::Algorithm {
    const OPENSSL: &'static CStr;
}

impl Named for rind::aead::Aes128Gcm {
    const OPENSSL: &'static CStr = c"AES-128-GCM";
}

impl Named for rind::aead::Aes256Gcm {
    const OPENSSL: &'static CStr = c"AES-256-GCM";
}

impl Named for rind::aead::ChaCha20Poly1305 {
    const OPENSSL: &'static CStr = c"ChaCha20-Poly1305";
}

pub fn checked<A: Named>(key: &A::KeyBytes, row: Aead) -> (Sealer, Opener) {
    use rind::aead::{Key, Nonce};
    let mut seal = Sealer::new(A::OPENSSL, key.as_ref());
    let mut open = Opener::new(A::OPENSSL, key.as_ref());
    let mut expected = row.size.zeros();
    let tag = Key::<A>::new(key)
        .seal_in_place_separate_tag(
            Nonce::assume_unique_for_key(NONCE),
            &[row.aad],
            &mut expected,
        )
        .unwrap();
    let mut buf = row.size.zeros();
    let mut actual = seal.seal(&NONCE, row.aad, &mut buf);
    assert_eq!(actual, tag.as_ref());
    assert_eq!(buf, expected);
    open.open(&NONCE, row.aad, &mut actual, &mut buf);
    assert!(buf.iter().all(|&b| b == 0));
    (seal, open)
}
