//! Reusable OpenSSL 3 EVP handles and contexts for `rind-bench`.
//!
//! Fetches algorithm handles (`EVP_MD`, `EVP_MAC`, `EVP_KDF`) and allocates
//! reusable contexts once in benchmark setup so timed iterations measure
//! OpenSSL's cryptographic code instead of OpenSSL 3 provider lookups, context
//! construction, or per-call `Vec` allocations.

#![allow(dead_code)]

use std::ffi::{CStr, c_char, c_int, c_uchar};
use std::ptr;

use foreign_types::{ForeignType, ForeignTypeRef};
use openssl::error::ErrorStack;
use openssl::pkey::{HasPrivate, HasPublic, PKey, PKeyRef, Private, Public};

const EVP_MD_CTX_FLAG_FINALISE: c_int = 0x0200;

unsafe extern "C" {
    fn EVP_MD_CTX_set_flags(ctx: *mut openssl_sys::EVP_MD_CTX, flags: c_int);

    fn EVP_DigestInit_ex2(
        ctx: *mut openssl_sys::EVP_MD_CTX,
        type_: *const openssl_sys::EVP_MD,
        params: *const openssl_sys::OSSL_PARAM,
    ) -> c_int;

    fn EVP_DigestSignInit_ex(
        ctx: *mut openssl_sys::EVP_MD_CTX,
        pctx: *mut *mut openssl_sys::EVP_PKEY_CTX,
        mdname: *const c_char,
        libctx: *mut openssl_sys::OSSL_LIB_CTX,
        props: *const c_char,
        pkey: *mut openssl_sys::EVP_PKEY,
        params: *const openssl_sys::OSSL_PARAM,
    ) -> c_int;

    fn EVP_DigestVerifyInit_ex(
        ctx: *mut openssl_sys::EVP_MD_CTX,
        pctx: *mut *mut openssl_sys::EVP_PKEY_CTX,
        mdname: *const c_char,
        libctx: *mut openssl_sys::OSSL_LIB_CTX,
        props: *const c_char,
        pkey: *mut openssl_sys::EVP_PKEY,
        params: *const openssl_sys::OSSL_PARAM,
    ) -> c_int;

    fn EVP_KDF_CTX_set_params(
        ctx: *mut openssl_sys::EVP_KDF_CTX,
        params: *const openssl_sys::OSSL_PARAM,
    ) -> c_int;

    fn EVP_PKEY_CTX_set_params(
        ctx: *mut openssl_sys::EVP_PKEY_CTX,
        params: *const openssl_sys::OSSL_PARAM,
    ) -> c_int;

    fn EVP_PKEY_generate(
        ctx: *mut openssl_sys::EVP_PKEY_CTX,
        ppkey: *mut *mut openssl_sys::EVP_PKEY,
    ) -> c_int;

    fn EVP_PKEY_fromdata_init(ctx: *mut openssl_sys::EVP_PKEY_CTX) -> c_int;

    fn EVP_PKEY_fromdata(
        ctx: *mut openssl_sys::EVP_PKEY_CTX,
        ppkey: *mut *mut openssl_sys::EVP_PKEY,
        selection: c_int,
        param: *mut openssl_sys::OSSL_PARAM,
    ) -> c_int;

    fn EVP_PKEY_get_raw_public_key(
        pkey: *const openssl_sys::EVP_PKEY,
        pub_: *mut c_uchar,
        len: *mut usize,
    ) -> c_int;

    fn EVP_PKEY_get_octet_string_param(
        pkey: *const openssl_sys::EVP_PKEY,
        key_name: *const c_char,
        buf: *mut c_uchar,
        max_buf_sz: usize,
        out_sz: *mut usize,
    ) -> c_int;

    fn OSSL_PARAM_construct_int(key: *const c_char, buf: *mut c_int) -> openssl_sys::OSSL_PARAM;

    fn OSSL_PARAM_construct_utf8_string(
        key: *const c_char,
        buf: *mut c_char,
        bsize: usize,
    ) -> openssl_sys::OSSL_PARAM;
}

#[inline]
pub fn check(rc: c_int, op: &str) {
    assert_eq!(rc, 1, "{op} failed: {}", ErrorStack::get());
}

#[inline]
pub fn check_ptr<T>(ptr: *mut T, op: &str) -> *mut T {
    assert!(!ptr.is_null(), "{op} failed: {}", ErrorStack::get());
    ptr
}

/// Copies a short NUL-terminated ASCII name onto the stack so OpenSSL's
/// `OSSL_PARAM_construct_utf8_string` receives a mutable pointer without
/// casting away `const`.
fn copy_cstr<const N: usize>(s: &CStr) -> [c_char; N] {
    let bytes = s.to_bytes_with_nul();
    assert!(bytes.len() <= N, "name too long for buffer: {s:?}");
    let mut buf = [0 as c_char; N];
    for (dst, &src) in buf.iter_mut().zip(bytes) {
        *dst = src as c_char;
    }
    buf
}

/// A fetched `EVP_MD` paired with a pre-allocated `EVP_MD_CTX`.
pub struct Digest {
    md: *mut openssl_sys::EVP_MD,
    ctx: *mut openssl_sys::EVP_MD_CTX,
}

impl Digest {
    pub fn new(name: &CStr) -> Self {
        openssl::init();
        unsafe {
            let md = check_ptr(
                openssl_sys::EVP_MD_fetch(ptr::null_mut(), name.as_ptr(), ptr::null()),
                "EVP_MD_fetch",
            );
            let ctx = check_ptr(openssl_sys::EVP_MD_CTX_new(), "EVP_MD_CTX_new");
            check(
                EVP_DigestInit_ex2(ctx, md, ptr::null()),
                "EVP_DigestInit_ex2",
            );
            Self { md, ctx }
        }
    }

    pub fn hash<const N: usize>(&mut self, input: &[u8]) -> [u8; N] {
        let mut out = [0u8; N];
        let mut out_len = 0u32;
        unsafe {
            assert_eq!(openssl_sys::EVP_MD_CTX_size(self.ctx) as usize, N);
            check(
                EVP_DigestInit_ex2(self.ctx, ptr::null(), ptr::null()),
                "EVP_DigestInit_ex2",
            );
            check(
                openssl_sys::EVP_DigestUpdate(self.ctx, input.as_ptr().cast(), input.len()),
                "EVP_DigestUpdate",
            );
            check(
                openssl_sys::EVP_DigestFinal_ex(self.ctx, out.as_mut_ptr(), &mut out_len),
                "EVP_DigestFinal_ex",
            );
        }
        assert_eq!(out_len as usize, N);
        out
    }
}

impl Drop for Digest {
    fn drop(&mut self) {
        unsafe {
            openssl_sys::EVP_MD_CTX_free(self.ctx);
            openssl_sys::EVP_MD_free(self.md);
        }
    }
}

/// A fetched `EVP_MAC` ("HMAC") paired with a pre-allocated `EVP_MAC_CTX`
/// whose digest is configured once in setup.
pub struct Hmac {
    mac: *mut openssl_sys::EVP_MAC,
    ctx: *mut openssl_sys::EVP_MAC_CTX,
}

impl Hmac {
    pub fn new(digest: &CStr) -> Self {
        openssl::init();
        unsafe {
            let mac = check_ptr(
                openssl_sys::EVP_MAC_fetch(ptr::null_mut(), c"HMAC".as_ptr(), ptr::null()),
                "EVP_MAC_fetch",
            );
            let ctx = check_ptr(openssl_sys::EVP_MAC_CTX_new(mac), "EVP_MAC_CTX_new");
            let mut digest_buf = copy_cstr::<32>(digest);
            let params = [
                OSSL_PARAM_construct_utf8_string(c"digest".as_ptr(), digest_buf.as_mut_ptr(), 0),
                openssl_sys::OSSL_PARAM_construct_end(),
            ];
            check(
                openssl_sys::EVP_MAC_CTX_set_params(ctx, params.as_ptr()),
                "EVP_MAC_CTX_set_params",
            );
            Self { mac, ctx }
        }
    }

    pub fn new_keyed(digest: &CStr, key: &[u8]) -> Self {
        let this = Self::new(digest);
        unsafe {
            check(
                openssl_sys::EVP_MAC_init(this.ctx, key.as_ptr(), key.len(), ptr::null()),
                "EVP_MAC_init",
            );
        }
        this
    }

    /// Re-keys the reused context with `key`, then MACs `input`.
    pub fn mac<const N: usize>(&mut self, key: &[u8], input: &[u8]) -> [u8; N] {
        let mut out = [0u8; N];
        let mut out_len = 0usize;
        unsafe {
            check(
                openssl_sys::EVP_MAC_init(self.ctx, key.as_ptr(), key.len(), ptr::null()),
                "EVP_MAC_init",
            );
            check(
                openssl_sys::EVP_MAC_update(self.ctx, input.as_ptr(), input.len()),
                "EVP_MAC_update",
            );
            check(
                openssl_sys::EVP_MAC_final(self.ctx, out.as_mut_ptr(), &mut out_len, N),
                "EVP_MAC_final",
            );
        }
        assert_eq!(out_len, N);
        out
    }

    /// Reinitializes the pre-keyed context (`key = NULL`) and MACs `input`.
    pub fn mac_reused<const N: usize>(&mut self, input: &[u8]) -> [u8; N] {
        let mut out = [0u8; N];
        let mut out_len = 0usize;
        unsafe {
            check(
                openssl_sys::EVP_MAC_init(self.ctx, ptr::null(), 0, ptr::null()),
                "EVP_MAC_init",
            );
            check(
                openssl_sys::EVP_MAC_update(self.ctx, input.as_ptr(), input.len()),
                "EVP_MAC_update",
            );
            check(
                openssl_sys::EVP_MAC_final(self.ctx, out.as_mut_ptr(), &mut out_len, N),
                "EVP_MAC_final",
            );
        }
        assert_eq!(out_len, N);
        out
    }
}

impl Drop for Hmac {
    fn drop(&mut self) {
        unsafe {
            openssl_sys::EVP_MAC_CTX_free(self.ctx);
            openssl_sys::EVP_MAC_free(self.mac);
        }
    }
}

/// A fetched `EVP_KDF` ("HKDF") paired with a pre-allocated `EVP_KDF_CTX`
/// configured once in setup.
pub struct Hkdf {
    kdf: *mut openssl_sys::EVP_KDF,
    ctx: *mut openssl_sys::EVP_KDF_CTX,
}

impl Hkdf {
    pub fn new(
        digest: &CStr,
        expand_only: bool,
        salt: Option<&[u8]>,
        key: &[u8],
        info: &[u8],
    ) -> Self {
        openssl::init();
        unsafe {
            let kdf = check_ptr(
                openssl_sys::EVP_KDF_fetch(ptr::null_mut(), c"HKDF".as_ptr(), ptr::null()),
                "EVP_KDF_fetch",
            );
            let ctx = check_ptr(openssl_sys::EVP_KDF_CTX_new(kdf), "EVP_KDF_CTX_new");
            let mut digest_buf = copy_cstr::<32>(digest);
            let mut mode = if expand_only {
                openssl_sys::EVP_KDF_HKDF_MODE_EXPAND_ONLY
            } else {
                openssl_sys::EVP_KDF_HKDF_MODE_EXTRACT_AND_EXPAND
            };
            let mut key_buf = key.to_vec();
            let mut info_buf = info.to_vec();
            let mut salt_buf = salt.map(|s| s.to_vec());

            let mut params = Vec::with_capacity(6);
            params.push(OSSL_PARAM_construct_utf8_string(
                c"digest".as_ptr(),
                digest_buf.as_mut_ptr(),
                0,
            ));
            params.push(OSSL_PARAM_construct_int(c"mode".as_ptr(), &mut mode));
            if let Some(salt_buf) = salt_buf.as_mut() {
                params.push(openssl_sys::OSSL_PARAM_construct_octet_string(
                    c"salt".as_ptr(),
                    salt_buf.as_mut_ptr().cast(),
                    salt_buf.len(),
                ));
            }
            params.push(openssl_sys::OSSL_PARAM_construct_octet_string(
                c"key".as_ptr(),
                key_buf.as_mut_ptr().cast(),
                key_buf.len(),
            ));
            params.push(openssl_sys::OSSL_PARAM_construct_octet_string(
                c"info".as_ptr(),
                info_buf.as_mut_ptr().cast(),
                info_buf.len(),
            ));
            params.push(openssl_sys::OSSL_PARAM_construct_end());

            check(
                EVP_KDF_CTX_set_params(ctx, params.as_ptr()),
                "EVP_KDF_CTX_set_params",
            );
            Self { kdf, ctx }
        }
    }

    pub fn derive<const N: usize>(&mut self) -> [u8; N] {
        let mut out = [0u8; N];
        unsafe {
            check(
                openssl_sys::EVP_KDF_derive(self.ctx, out.as_mut_ptr(), N, ptr::null()),
                "EVP_KDF_derive",
            );
        }
        out
    }
}

impl Drop for Hkdf {
    fn drop(&mut self) {
        unsafe {
            openssl_sys::EVP_KDF_CTX_free(self.ctx);
            openssl_sys::EVP_KDF_free(self.kdf);
        }
    }
}

/// A pre-initialized key-generation `EVP_PKEY_CTX`.
pub struct Keygen {
    ctx: *mut openssl_sys::EVP_PKEY_CTX,
}

impl Keygen {
    pub fn new(algorithm: &CStr) -> Self {
        openssl::init();
        unsafe {
            let ctx = check_ptr(
                openssl_sys::EVP_PKEY_CTX_new_from_name(
                    ptr::null_mut(),
                    algorithm.as_ptr(),
                    ptr::null(),
                ),
                "EVP_PKEY_CTX_new_from_name",
            );
            check(
                openssl_sys::EVP_PKEY_keygen_init(ctx),
                "EVP_PKEY_keygen_init",
            );
            Self { ctx }
        }
    }

    pub fn new_ec(group: &CStr) -> Self {
        let this = Self::new(c"EC");
        let mut group_buf = copy_cstr::<32>(group);
        unsafe {
            let params = [
                OSSL_PARAM_construct_utf8_string(c"group".as_ptr(), group_buf.as_mut_ptr(), 0),
                openssl_sys::OSSL_PARAM_construct_end(),
            ];
            check(
                EVP_PKEY_CTX_set_params(this.ctx, params.as_ptr()),
                "EVP_PKEY_CTX_set_params(group)",
            );
        }
        this
    }

    pub fn generate(&mut self) -> PKey<Private> {
        let mut pkey = ptr::null_mut();
        unsafe {
            check(EVP_PKEY_generate(self.ctx, &mut pkey), "EVP_PKEY_generate");
            PKey::from_ptr(check_ptr(pkey, "EVP_PKEY_generate"))
        }
    }
}

impl Drop for Keygen {
    fn drop(&mut self) {
        unsafe {
            openssl_sys::EVP_PKEY_CTX_free(self.ctx);
        }
    }
}

/// Extracts a raw public key into a fixed-size stack buffer without heap allocation.
pub fn raw_public_key<const N: usize, T: HasPublic>(key: &PKeyRef<T>) -> [u8; N] {
    let mut out = [0u8; N];
    let mut len = N;
    unsafe {
        check(
            EVP_PKEY_get_raw_public_key(key.as_ptr(), out.as_mut_ptr(), &mut len),
            "EVP_PKEY_get_raw_public_key",
        );
    }
    assert_eq!(len, N);
    out
}

/// Extracts an EC uncompressed public key (`"pub"`) into a stack buffer.
pub fn ec_public_key<const N: usize, T: HasPublic>(key: &PKeyRef<T>) -> [u8; N] {
    let mut out = [0u8; N];
    let mut len = 0usize;
    unsafe {
        check(
            EVP_PKEY_get_octet_string_param(
                key.as_ptr(),
                c"pub".as_ptr(),
                out.as_mut_ptr(),
                N,
                &mut len,
            ),
            "EVP_PKEY_get_octet_string_param(pub)",
        );
    }
    assert_eq!(len, N);
    out
}

/// A pre-initialized `EVP_MD_CTX` for repeated one-shot signing with a fixed key.
pub struct DigestSigner<T: HasPrivate> {
    _key: PKey<T>,
    ctx: *mut openssl_sys::EVP_MD_CTX,
    rsa_pss: bool,
}

impl<T: HasPrivate> DigestSigner<T> {
    pub fn new(key: PKey<T>, mdname: Option<&CStr>) -> Self {
        Self::new_with_params(key, mdname, ptr::null(), false)
    }

    pub fn new_rsa_pss(key: PKey<T>, mdname: &CStr) -> Self {
        let mut pad = copy_cstr::<16>(c"pss");
        let mut saltlen = copy_cstr::<16>(c"digest");
        let params = unsafe {
            [
                OSSL_PARAM_construct_utf8_string(c"pad-mode".as_ptr(), pad.as_mut_ptr(), 0),
                OSSL_PARAM_construct_utf8_string(c"saltlen".as_ptr(), saltlen.as_mut_ptr(), 0),
                openssl_sys::OSSL_PARAM_construct_end(),
            ]
        };
        Self::new_with_params(key, Some(mdname), params.as_ptr(), true)
    }

    fn new_with_params(
        key: PKey<T>,
        mdname: Option<&CStr>,
        params: *const openssl_sys::OSSL_PARAM,
        rsa_pss: bool,
    ) -> Self {
        openssl::init();
        unsafe {
            let ctx = check_ptr(openssl_sys::EVP_MD_CTX_new(), "EVP_MD_CTX_new");
            EVP_MD_CTX_set_flags(ctx, EVP_MD_CTX_FLAG_FINALISE);
            check(
                EVP_DigestSignInit_ex(
                    ctx,
                    ptr::null_mut(),
                    mdname.map_or(ptr::null(), CStr::as_ptr),
                    ptr::null_mut(),
                    ptr::null(),
                    key.as_ptr(),
                    params,
                ),
                "EVP_DigestSignInit_ex",
            );
            Self {
                _key: key,
                ctx,
                rsa_pss,
            }
        }
    }

    pub fn sign_into(&mut self, message: &[u8], out: &mut [u8]) -> usize {
        let mut len = out.len();
        unsafe {
            if self.rsa_pss {
                let mut pad = copy_cstr::<16>(c"pss");
                let mut saltlen = copy_cstr::<16>(c"digest");
                let pss_params = [
                    OSSL_PARAM_construct_utf8_string(c"pad-mode".as_ptr(), pad.as_mut_ptr(), 0),
                    OSSL_PARAM_construct_utf8_string(c"saltlen".as_ptr(), saltlen.as_mut_ptr(), 0),
                    openssl_sys::OSSL_PARAM_construct_end(),
                ];
                check(
                    EVP_DigestSignInit_ex(
                        self.ctx,
                        ptr::null_mut(),
                        ptr::null(),
                        ptr::null_mut(),
                        ptr::null(),
                        ptr::null_mut(),
                        pss_params.as_ptr(),
                    ),
                    "EVP_DigestSignInit_ex(reinit)",
                );
            } else {
                check(
                    EVP_DigestSignInit_ex(
                        self.ctx,
                        ptr::null_mut(),
                        ptr::null(),
                        ptr::null_mut(),
                        ptr::null(),
                        ptr::null_mut(),
                        ptr::null(),
                    ),
                    "EVP_DigestSignInit_ex(reinit)",
                );
            }
            check(
                openssl_sys::EVP_DigestSign(
                    self.ctx,
                    out.as_mut_ptr(),
                    &mut len,
                    message.as_ptr(),
                    message.len(),
                ),
                "EVP_DigestSign",
            );
        }
        len
    }

    pub fn sign_array<const N: usize>(&mut self, message: &[u8]) -> [u8; N] {
        let mut out = [0u8; N];
        let len = self.sign_into(message, &mut out);
        assert_eq!(len, N);
        out
    }

    pub fn key(&self) -> &PKey<T> {
        &self._key
    }
}

impl<T: HasPrivate> Drop for DigestSigner<T> {
    fn drop(&mut self) {
        unsafe {
            openssl_sys::EVP_MD_CTX_free(self.ctx);
        }
    }
}

/// A pre-initialized `EVP_MD_CTX` for repeated one-shot verification with a fixed key.
pub struct DigestVerifier<T: HasPublic> {
    _key: PKey<T>,
    ctx: *mut openssl_sys::EVP_MD_CTX,
}

impl<T: HasPublic> DigestVerifier<T> {
    pub fn new(key: PKey<T>, mdname: Option<&CStr>) -> Self {
        openssl::init();
        unsafe {
            let ctx = check_ptr(openssl_sys::EVP_MD_CTX_new(), "EVP_MD_CTX_new");
            EVP_MD_CTX_set_flags(ctx, EVP_MD_CTX_FLAG_FINALISE);
            check(
                EVP_DigestVerifyInit_ex(
                    ctx,
                    ptr::null_mut(),
                    mdname.map_or(ptr::null(), CStr::as_ptr),
                    ptr::null_mut(),
                    ptr::null(),
                    key.as_ptr(),
                    ptr::null(),
                ),
                "EVP_DigestVerifyInit_ex",
            );
            Self { _key: key, ctx }
        }
    }

    pub fn verify(&mut self, message: &[u8], signature: &[u8]) {
        unsafe {
            check(
                EVP_DigestVerifyInit_ex(
                    self.ctx,
                    ptr::null_mut(),
                    ptr::null(),
                    ptr::null_mut(),
                    ptr::null(),
                    ptr::null_mut(),
                    ptr::null(),
                ),
                "EVP_DigestVerifyInit_ex(reinit)",
            );
            check(
                openssl_sys::EVP_DigestVerify(
                    self.ctx,
                    signature.as_ptr(),
                    signature.len(),
                    message.as_ptr(),
                    message.len(),
                ),
                "EVP_DigestVerify",
            );
        }
    }
}

impl<T: HasPublic> Drop for DigestVerifier<T> {
    fn drop(&mut self) {
        unsafe {
            openssl_sys::EVP_MD_CTX_free(self.ctx);
        }
    }
}

/// A reusable `EVP_MD_CTX` (and optional fetched `EVP_MD`) for rows that parse
/// a fresh public key per verification call. Each verification resets the
/// `EVP_MD_CTX` before binding the new key so OpenSSL never reuses the
/// previous key's `EVP_PKEY_CTX`.
pub struct ReusableVerifyCtx {
    md: *mut openssl_sys::EVP_MD,
    ctx: *mut openssl_sys::EVP_MD_CTX,
}

impl ReusableVerifyCtx {
    pub fn new(mdname: Option<&CStr>) -> Self {
        openssl::init();
        unsafe {
            let md = match mdname {
                Some(name) => check_ptr(
                    openssl_sys::EVP_MD_fetch(ptr::null_mut(), name.as_ptr(), ptr::null()),
                    "EVP_MD_fetch",
                ),
                None => ptr::null_mut(),
            };
            let ctx = check_ptr(openssl_sys::EVP_MD_CTX_new(), "EVP_MD_CTX_new");
            Self { md, ctx }
        }
    }

    pub fn try_verify<T: HasPublic>(
        &mut self,
        key: &PKeyRef<T>,
        message: &[u8],
        signature: &[u8],
    ) -> bool {
        unsafe {
            check(openssl_sys::EVP_MD_CTX_reset(self.ctx), "EVP_MD_CTX_reset");
            EVP_MD_CTX_set_flags(self.ctx, EVP_MD_CTX_FLAG_FINALISE);
            check(
                openssl_sys::EVP_DigestVerifyInit(
                    self.ctx,
                    ptr::null_mut(),
                    self.md,
                    ptr::null_mut(),
                    key.as_ptr(),
                ),
                "EVP_DigestVerifyInit",
            );
            let rc = openssl_sys::EVP_DigestVerify(
                self.ctx,
                signature.as_ptr(),
                signature.len(),
                message.as_ptr(),
                message.len(),
            );
            if rc == 1 {
                true
            } else {
                let _ = ErrorStack::get();
                false
            }
        }
    }

    pub fn verify<T: HasPublic>(&mut self, key: &PKeyRef<T>, message: &[u8], signature: &[u8]) {
        assert!(
            self.try_verify(key, message, signature),
            "EVP_DigestVerify failed"
        );
    }

    pub fn try_verify_rsa_pss<T: HasPublic>(
        &mut self,
        key: &PKeyRef<T>,
        message: &[u8],
        signature: &[u8],
    ) -> bool {
        unsafe {
            check(openssl_sys::EVP_MD_CTX_reset(self.ctx), "EVP_MD_CTX_reset");
            EVP_MD_CTX_set_flags(self.ctx, EVP_MD_CTX_FLAG_FINALISE);
            let mut pctx = ptr::null_mut();
            check(
                openssl_sys::EVP_DigestVerifyInit(
                    self.ctx,
                    &mut pctx,
                    self.md,
                    ptr::null_mut(),
                    key.as_ptr(),
                ),
                "EVP_DigestVerifyInit(RSA-PSS)",
            );
            let pctx = openssl::pkey_ctx::PkeyCtxRef::<T>::from_ptr_mut(check_ptr(
                pctx,
                "EVP_DigestVerifyInit(RSA-PSS) pctx",
            ));
            pctx.set_rsa_padding(openssl::rsa::Padding::PKCS1_PSS)
                .unwrap();
            pctx.set_rsa_pss_saltlen(openssl::sign::RsaPssSaltlen::DIGEST_LENGTH)
                .unwrap();
            let rc = openssl_sys::EVP_DigestVerify(
                self.ctx,
                signature.as_ptr(),
                signature.len(),
                message.as_ptr(),
                message.len(),
            );
            if rc == 1 {
                true
            } else {
                let _ = ErrorStack::get();
                false
            }
        }
    }

    pub fn verify_rsa_pss<T: HasPublic>(
        &mut self,
        key: &PKeyRef<T>,
        message: &[u8],
        signature: &[u8],
    ) {
        assert!(
            self.try_verify_rsa_pss(key, message, signature),
            "EVP_DigestVerify(RSA-PSS) failed"
        );
    }
}

impl Drop for ReusableVerifyCtx {
    fn drop(&mut self) {
        unsafe {
            openssl_sys::EVP_MD_CTX_free(self.ctx);
            if !self.md.is_null() {
                openssl_sys::EVP_MD_free(self.md);
            }
        }
    }
}

/// A reusable `EVP_PKEY_CTX` for constructing provider-native EC public keys
/// from uncompressed SEC 1 point encodings via `EVP_PKEY_fromdata`.
pub struct EcPublicParser {
    ctx: *mut openssl_sys::EVP_PKEY_CTX,
    group_name: [c_char; 32],
}

impl EcPublicParser {
    pub fn new(group_name: &CStr) -> Self {
        openssl::init();
        unsafe {
            let ctx = check_ptr(
                openssl_sys::EVP_PKEY_CTX_new_from_name(
                    ptr::null_mut(),
                    c"EC".as_ptr(),
                    ptr::null(),
                ),
                "EVP_PKEY_CTX_new_from_name(EC)",
            );
            check(EVP_PKEY_fromdata_init(ctx), "EVP_PKEY_fromdata_init");
            Self {
                ctx,
                group_name: copy_cstr::<32>(group_name),
            }
        }
    }

    pub fn parse(&mut self, encoded: &[u8]) -> PKey<Public> {
        let mut pub_buf = [0u8; 133];
        assert!(encoded.len() <= pub_buf.len());
        pub_buf[..encoded.len()].copy_from_slice(encoded);
        let mut pkey = ptr::null_mut();
        unsafe {
            let mut params = [
                OSSL_PARAM_construct_utf8_string(
                    c"group".as_ptr(),
                    self.group_name.as_mut_ptr(),
                    0,
                ),
                openssl_sys::OSSL_PARAM_construct_octet_string(
                    c"pub".as_ptr(),
                    pub_buf.as_mut_ptr().cast(),
                    encoded.len(),
                ),
                openssl_sys::OSSL_PARAM_construct_end(),
            ];
            check(
                EVP_PKEY_fromdata(
                    self.ctx,
                    &mut pkey,
                    openssl_sys::EVP_PKEY_PUBLIC_KEY,
                    params.as_mut_ptr(),
                ),
                "EVP_PKEY_fromdata(EC)",
            );
            PKey::from_ptr(check_ptr(pkey, "EVP_PKEY_fromdata(EC)"))
        }
    }
}

impl Drop for EcPublicParser {
    fn drop(&mut self) {
        unsafe {
            openssl_sys::EVP_PKEY_CTX_free(self.ctx);
        }
    }
}
