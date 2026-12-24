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
pub struct Digest<const N: usize> {
    md: *mut openssl_sys::EVP_MD,
    ctx: *mut openssl_sys::EVP_MD_CTX,
}

impl<const N: usize> Digest<N> {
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
            assert_eq!(openssl_sys::EVP_MD_CTX_size(ctx) as usize, N);
            Self { md, ctx }
        }
    }

    pub fn hash(&mut self, input: &[u8]) -> [u8; N] {
        let mut out = [0u8; N];
        let mut out_len = 0u32;
        unsafe {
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

impl<const N: usize> Drop for Digest<N> {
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

// The setter and derive APIs only read octets. Keep their backing slices
// alive through the call, including when OpenSSL copies them into a context.
fn octets(name: &'static CStr, bytes: &[u8]) -> openssl_sys::OSSL_PARAM {
    // SAFETY: construction records the address and length without writing.
    unsafe {
        openssl_sys::OSSL_PARAM_construct_octet_string(
            name.as_ptr(),
            bytes.as_ptr().cast_mut().cast(),
            bytes.len(),
        )
    }
}

pub struct Kdf {
    ctx: *mut openssl_sys::EVP_KDF_CTX,
}

impl Kdf {
    pub fn new(name: &CStr) -> Self {
        openssl::init();
        // SAFETY: new retains the fetched algorithm until context teardown.
        unsafe {
            let kdf = check_ptr(
                openssl_sys::EVP_KDF_fetch(ptr::null_mut(), name.as_ptr(), ptr::null()),
                "EVP_KDF_fetch",
            );
            let ctx = openssl_sys::EVP_KDF_CTX_new(kdf);
            openssl_sys::EVP_KDF_free(kdf);
            Self {
                ctx: check_ptr(ctx, "EVP_KDF_CTX_new"),
            }
        }
    }

    pub fn argon2id(
        &mut self,
        password: &[u8],
        salt: &[u8],
        mut iter: u32,
        mut lanes: u32,
        mut memory: u32,
        out: &mut [u8],
    ) {
        // SAFETY: all inputs and the output remain live through derive.
        unsafe {
            let params = [
                octets(c"pass", password),
                octets(c"salt", salt),
                openssl_sys::OSSL_PARAM_construct_uint(c"iter".as_ptr(), &mut iter),
                openssl_sys::OSSL_PARAM_construct_uint(c"lanes".as_ptr(), &mut lanes),
                openssl_sys::OSSL_PARAM_construct_uint(c"memcost".as_ptr(), &mut memory),
                openssl_sys::OSSL_PARAM_construct_end(),
            ];
            check(
                openssl_sys::EVP_KDF_derive(self.ctx, out.as_mut_ptr(), out.len(), params.as_ptr()),
                "ARGON2ID",
            );
        }
    }
}

impl Drop for Kdf {
    fn drop(&mut self) {
        // SAFETY: unique ownership of the context.
        unsafe { openssl_sys::EVP_KDF_CTX_free(self.ctx) }
    }
}

pub struct Hkdf(Kdf);
impl Hkdf {
    pub fn new(digest: &CStr, prk: Option<&[u8]>) -> Self {
        let kdf = Kdf::new(c"HKDF");
        let mut digest = copy_cstr::<32>(digest);
        let mut mode = if prk.is_some() {
            openssl_sys::EVP_KDF_HKDF_MODE_EXPAND_ONLY
        } else {
            openssl_sys::EVP_KDF_HKDF_MODE_EXTRACT_AND_EXPAND
        };
        // SAFETY: set_params copies the fixed inputs before returning.
        unsafe {
            let params = [
                OSSL_PARAM_construct_utf8_string(c"digest".as_ptr(), digest.as_mut_ptr(), 0),
                OSSL_PARAM_construct_int(c"mode".as_ptr(), &mut mode),
                prk.map_or_else(
                    || openssl_sys::OSSL_PARAM_construct_end(),
                    |key| octets(c"key", key),
                ),
                openssl_sys::OSSL_PARAM_construct_end(),
            ];
            check(
                EVP_KDF_CTX_set_params(kdf.ctx, params.as_ptr()),
                "EVP_KDF_CTX_set_params",
            );
        }
        Self(kdf)
    }

    pub fn derive_expand(&mut self, info: &[u8]) -> [u8; 32] {
        // SAFETY: the terminated array borrows info for this call only.
        unsafe {
            self.derive(&[
                octets(c"info", info),
                openssl_sys::OSSL_PARAM_construct_end(),
            ])
        }
    }

    pub fn derive_extract_expand(&mut self, salt: &[u8], key: &[u8], info: &[u8]) -> [u8; 32] {
        // SAFETY: the terminated array borrows inputs for this call only.
        unsafe {
            self.derive(&[
                octets(c"salt", salt),
                octets(c"key", key),
                octets(c"info", info),
                openssl_sys::OSSL_PARAM_construct_end(),
            ])
        }
    }

    unsafe fn derive(&mut self, params: &[openssl_sys::OSSL_PARAM]) -> [u8; 32] {
        let mut out = [0; 32];
        // SAFETY: callers supply live, terminated inputs and out has 32 bytes.
        unsafe {
            check(
                openssl_sys::EVP_KDF_derive(
                    self.0.ctx,
                    out.as_mut_ptr(),
                    out.len(),
                    params.as_ptr(),
                ),
                "HKDF",
            );
        }
        out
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
    params: Option<[openssl_sys::OSSL_PARAM; 3]>,
    _key: PKey<T>,
    ctx: *mut openssl_sys::EVP_MD_CTX,
}

impl<T: HasPrivate> DigestSigner<T> {
    pub fn new(key: PKey<T>, mdname: Option<&CStr>) -> Self {
        Self::new_with_params(key, mdname, None)
    }

    pub fn new_rsa_pss(key: PKey<T>, mdname: &CStr) -> Self {
        // Null parameters on reinit lose PSS settings in OpenSSL 3.5.
        // SAFETY: the input-only parameters borrow static NUL-terminated strings.
        let params = unsafe {
            [
                OSSL_PARAM_construct_utf8_string(
                    c"pad-mode".as_ptr(),
                    c"pss".as_ptr().cast_mut(),
                    0,
                ),
                OSSL_PARAM_construct_utf8_string(
                    c"saltlen".as_ptr(),
                    c"digest".as_ptr().cast_mut(),
                    0,
                ),
                openssl_sys::OSSL_PARAM_construct_end(),
            ]
        };
        Self::new_with_params(key, Some(mdname), Some(params))
    }

    fn new_with_params(
        key: PKey<T>,
        mdname: Option<&CStr>,
        params: Option<[openssl_sys::OSSL_PARAM; 3]>,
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
                    params.as_ref().map_or(ptr::null(), |p| p.as_ptr()),
                ),
                "EVP_DigestSignInit_ex",
            );
            Self {
                params,
                _key: key,
                ctx,
            }
        }
    }

    pub fn sign_into(&mut self, message: &[u8], out: &mut [u8]) -> usize {
        let mut len = out.len();
        unsafe {
            check(
                EVP_DigestSignInit_ex(
                    self.ctx,
                    ptr::null_mut(),
                    ptr::null(),
                    ptr::null_mut(),
                    ptr::null(),
                    ptr::null_mut(),
                    self.params.as_ref().map_or(ptr::null(), |p| p.as_ptr()),
                ),
                "EVP_DigestSignInit_ex(reinit)",
            );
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
            let pctx = check_ptr(pctx, "EVP_DigestVerifyInit(RSA-PSS) pctx");
            check(
                openssl_sys::EVP_PKEY_CTX_set_rsa_padding(pctx, openssl_sys::RSA_PKCS1_PSS_PADDING),
                "EVP_PKEY_CTX_set_rsa_padding",
            );
            // openssl/rsa.h, omitted by openssl-sys.
            const RSA_PSS_SALTLEN_DIGEST: c_int = -1;
            check(
                openssl_sys::EVP_PKEY_CTX_set_rsa_pss_saltlen(pctx, RSA_PSS_SALTLEN_DIGEST),
                "EVP_PKEY_CTX_set_rsa_pss_saltlen",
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

/// Reuse algorithm selection while importing a fresh public key each call.
pub struct PublicParser {
    ctx: *mut openssl_sys::EVP_PKEY_CTX,
    group: Option<[c_char; 32]>,
}

impl PublicParser {
    pub fn new(name: &CStr) -> Self {
        openssl::init();
        // SAFETY: the context owns the selected algorithm after lookup.
        unsafe {
            let ctx = check_ptr(
                openssl_sys::EVP_PKEY_CTX_new_from_name(
                    ptr::null_mut(),
                    name.as_ptr(),
                    ptr::null(),
                ),
                "EVP_PKEY_CTX_new_from_name",
            );
            check(EVP_PKEY_fromdata_init(ctx), "EVP_PKEY_fromdata_init");
            Self { ctx, group: None }
        }
    }

    pub fn ec(group: &CStr) -> Self {
        let mut parser = Self::new(c"EC");
        parser.group = Some(copy_cstr(group));
        parser
    }

    pub fn parse(&mut self, encoded: &[u8]) -> PKey<Public> {
        let mut key = ptr::null_mut();
        // SAFETY: fromdata reads the input parameters synchronously and
        // transfers a new EVP_PKEY reference on success.
        unsafe {
            let mut params = [
                octets(c"pub", encoded),
                openssl_sys::OSSL_PARAM_construct_end(),
                openssl_sys::OSSL_PARAM_construct_end(),
            ];
            if let Some(group) = &mut self.group {
                params[1] =
                    OSSL_PARAM_construct_utf8_string(c"group".as_ptr(), group.as_mut_ptr(), 0);
            }
            check(
                EVP_PKEY_fromdata(
                    self.ctx,
                    &mut key,
                    openssl_sys::EVP_PKEY_PUBLIC_KEY,
                    params.as_mut_ptr(),
                ),
                "EVP_PKEY_fromdata",
            );
            PKey::from_ptr(check_ptr(key, "EVP_PKEY_fromdata"))
        }
    }
}

impl Drop for PublicParser {
    fn drop(&mut self) {
        // SAFETY: unique context owner.
        unsafe { openssl_sys::EVP_PKEY_CTX_free(self.ctx) }
    }
}

unsafe extern "C" {
    fn EVP_PKEY_CTX_new_from_pkey(
        libctx: *mut openssl_sys::OSSL_LIB_CTX,
        key: *mut openssl_sys::EVP_PKEY,
        props: *const c_char,
    ) -> *mut openssl_sys::EVP_PKEY_CTX;
    fn EVP_PKEY_pairwise_check(ctx: *mut openssl_sys::EVP_PKEY_CTX) -> c_int;
}

pub fn key_ctx<T: HasPublic>(key: &PKeyRef<T>) -> openssl::pkey_ctx::PkeyCtx<T> {
    // SAFETY: the new context retains its own key reference.
    unsafe {
        openssl::pkey_ctx::PkeyCtx::from_ptr(check_ptr(
            EVP_PKEY_CTX_new_from_pkey(ptr::null_mut(), key.as_ptr(), ptr::null()),
            "EVP_PKEY_CTX_new_from_pkey",
        ))
    }
}

pub fn agree<const N: usize>(key: &PKeyRef<Private>, peer: &PKeyRef<Public>) -> [u8; N] {
    let ctx = key_ctx(key);
    let mut secret = [0; N];
    let mut len = N;
    // SAFETY: both keys remain live and len supplies the output capacity.
    unsafe {
        check(
            openssl_sys::EVP_PKEY_derive_init(ctx.as_ptr()),
            "EVP_PKEY_derive_init",
        );
        check(
            openssl_sys::EVP_PKEY_derive_set_peer(ctx.as_ptr(), peer.as_ptr()),
            "EVP_PKEY_derive_set_peer",
        );
        check(
            openssl_sys::EVP_PKEY_derive(ctx.as_ptr(), secret.as_mut_ptr(), &mut len),
            "EVP_PKEY_derive",
        );
    }
    assert_eq!(len, N);
    secret
}

/// The decoder retains the address of its output slot across calls.
pub struct Decoder<T> {
    ctx: *mut openssl_sys::OSSL_DECODER_CTX,
    slot: std::rc::Rc<std::cell::Cell<*mut openssl_sys::EVP_PKEY>>,
    marker: std::marker::PhantomData<T>,
}

impl Decoder<Public> {
    pub fn rsa() -> Self {
        Self::new(c"RSA", c"type-specific", openssl_sys::EVP_PKEY_PUBLIC_KEY)
    }
}

impl Decoder<Private> {
    pub fn rsa_private() -> Self {
        Self::new(c"RSA", c"type-specific", openssl_sys::EVP_PKEY_KEYPAIR)
    }

    pub fn ec_pkcs8() -> Self {
        Self::new(c"EC", c"PrivateKeyInfo", openssl_sys::EVP_PKEY_KEYPAIR)
    }

    pub fn ec_sec1() -> Self {
        Self::new(c"EC", c"type-specific", openssl_sys::EVP_PKEY_KEYPAIR)
    }

    pub fn checked_ec(&mut self, der: &[u8]) -> PKey<Private> {
        let key = self.decode(der);
        let ctx = key_ctx(&key);
        // OpenSSL 3.5 ec_validate checks the scalar range and d*G == Q.
        // ossl_ec_key_public_check skips n*Q on these cofactor-one curves.
        // SAFETY: ctx holds a decoded keypair throughout the check.
        unsafe {
            check(
                EVP_PKEY_pairwise_check(ctx.as_ptr()),
                "EVP_PKEY_pairwise_check",
            );
        }
        key
    }
}

impl<T> Decoder<T> {
    fn new(name: &'static CStr, structure: &'static CStr, selection: c_int) -> Self {
        openssl::init();
        let slot = std::rc::Rc::new(std::cell::Cell::new(ptr::null_mut()));
        // SAFETY: the slot has a stable address until after ctx is freed.
        let ctx = unsafe {
            check_ptr(
                openssl_sys::OSSL_DECODER_CTX_new_for_pkey(
                    slot.as_ptr(),
                    c"DER".as_ptr(),
                    structure.as_ptr(),
                    name.as_ptr(),
                    selection,
                    ptr::null_mut(),
                    ptr::null(),
                ),
                "OSSL_DECODER_CTX_new_for_pkey",
            )
        };
        Self {
            ctx,
            slot,
            marker: std::marker::PhantomData,
        }
    }

    pub fn decode(&mut self, der: &[u8]) -> PKey<T> {
        let mut input = der.as_ptr();
        let mut len = der.len();
        // SAFETY: input spans len bytes. The typed constructors select the
        // key material and take clears the decoder slot for the next call.
        unsafe {
            check(
                openssl_sys::OSSL_DECODER_from_data(self.ctx, &mut input, &mut len),
                "OSSL_DECODER_from_data",
            );
            let key = PKey::from_ptr(check_ptr(self.slot.take(), "decoded key"));
            assert_eq!(len, 0);
            key
        }
    }
}

impl<T> Drop for Decoder<T> {
    fn drop(&mut self) {
        // SAFETY: the slot is still live and ctx is uniquely owned.
        unsafe { openssl_sys::OSSL_DECODER_CTX_free(self.ctx) }
    }
}

pub fn pkcs8<const N: usize>(key: &PKeyRef<Private>) -> [u8; N] {
    let mut out = [0; N];
    let mut dest = out.as_mut_ptr();
    let mut remaining = N;
    // SAFETY: the encoder borrows key and advances dest within the supplied
    // capacity. RFC 8410 private key encodings have a fixed size per curve.
    unsafe {
        let ctx = check_ptr(
            openssl_sys::OSSL_ENCODER_CTX_new_for_pkey(
                key.as_ptr(),
                openssl_sys::EVP_PKEY_KEYPAIR,
                c"DER".as_ptr(),
                c"PrivateKeyInfo".as_ptr(),
                ptr::null(),
            ),
            "OSSL_ENCODER_CTX_new_for_pkey",
        );
        let rc = openssl_sys::OSSL_ENCODER_to_data(ctx, &mut dest, &mut remaining);
        openssl_sys::OSSL_ENCODER_CTX_free(ctx);
        check(rc, "OSSL_ENCODER_to_data");
    }
    assert_eq!(remaining, 0);
    out
}
