#[cfg(unix)]
use boring_sys as b;

fn main() {
    #[cfg(unix)]
    swole::main();
}
#[cfg(unix)]
use rind_bench_common::{Buf, SIZES, Size};
#[cfg(unix)]
type Cipher = unsafe extern "C" fn() -> *const b::EVP_CIPHER;
/// A heap cipher context keyed once in setup.
#[cfg(unix)]
struct Ctx(*mut b::EVP_CIPHER_CTX);
#[cfg(unix)]
impl Drop for Ctx {
    fn drop(&mut self) {
        // SAFETY: the context is owned only by this wrapper.
        unsafe { b::EVP_CIPHER_CTX_free(self.0) }
    }
}
#[cfg(unix)]
impl Ctx {
    fn new(cipher: Cipher, key: &[u8], encrypt: bool) -> Self {
        // SAFETY: a fresh context is owned (and freed) by the wrapper. Init copies the key
        // and IV, which are each at least the cipher's length.
        unsafe {
            let ctx = Self(b::EVP_CIPHER_CTX_new());
            assert!(!ctx.0.is_null());
            assert_eq!(
                b::EVP_CipherInit_ex(
                    ctx.0,
                    cipher(),
                    std::ptr::null_mut(),
                    key.as_ptr(),
                    [0; 16].as_ptr(),
                    encrypt.into()
                ),
                1
            );
            ctx
        }
    }
    /// Restarts the mode at a zero IV, keeping the key schedule.
    fn restart(&mut self) {
        // SAFETY: a keyed context; null cipher, key and direction keep the current ones.
        unsafe {
            assert_eq!(
                b::EVP_CipherInit_ex(
                    self.0,
                    std::ptr::null(),
                    std::ptr::null_mut(),
                    std::ptr::null(),
                    [0; 16].as_ptr(),
                    -1
                ),
                1
            );
        }
    }
    fn run(&mut self, input: &[u8], out: &mut [u8]) -> usize {
        assert!(out.len() >= input.len() + 16);
        out[..input.len()].copy_from_slice(input);
        self.restart();
        let mut len = 0;
        let mut last = 0;
        let data = out.as_mut_ptr();
        // SAFETY: a full extra block fits after input, and Update supports exact
        // aliasing on the first chunk.
        unsafe {
            assert_eq!(
                b::EVP_CipherUpdate(
                    self.0,
                    data,
                    &mut len,
                    data,
                    input.len().try_into().unwrap()
                ),
                1
            );
            assert_eq!(
                b::EVP_CipherFinal_ex(self.0, data.add(len as usize), &mut last),
                1
            );
        }
        (len + last) as usize
    }
}
#[cfg(unix)]
macro_rules! cbc {
    ($name:ident,$rind_alg:ty,$alg:ident,$cbc:ident,$len:literal,$enc:literal) => {
        mod $name {
            use super::*;
            type Input = (Ctx, Vec<u8>, Vec<u8>);
            fn setup(size: Size) -> Input {
                use rind::cipher::*;
                let key = [0; $len];
                let pt = vec![0; size.len];
                let mut ct = pt.clone();
                AesCbcEncryptingKey::<$rind_alg>::new(&key)
                    .encrypt(CbcIv::assume_unpredictable([0; 16]), &mut ct)
                    .unwrap();
                let (input, expected) = if $enc { (pt, ct) } else { (ct, pt) };
                let mut data = (Ctx::new(b::$cbc, &key, $enc), input, vec![0; size.len + 32]);
                let n = boringssl(&mut data);
                assert_eq!(data.2[..n], expected);
                data
            }
            #[swole::bench(args = SIZES,setup = setup)]
            fn boringssl((ctx, input, out): &mut Input) -> usize {
                ctx.run(input, out)
            }
        }
    };
}
/// A stack cipher context. Cleanup frees and wipes any key schedule.
#[cfg(unix)]
struct StackCtx(std::mem::MaybeUninit<b::EVP_CIPHER_CTX>);
#[cfg(unix)]
impl Drop for StackCtx {
    fn drop(&mut self) {
        // SAFETY: `new` initialized the context.
        unsafe { b::EVP_CIPHER_CTX_cleanup(self.0.as_mut_ptr()) };
    }
}
#[cfg(unix)]
impl StackCtx {
    fn new() -> Self {
        let mut ctx = std::mem::MaybeUninit::uninit();
        // SAFETY: init zeroes the context. The zero state holds no pointers, so it may move.
        unsafe { b::EVP_CIPHER_CTX_init(ctx.as_mut_ptr()) };
        Self(ctx)
    }
}
#[cfg(unix)]
macro_rules! aes_rows {
    ($ctr:ident,$key:ident,$rind_alg:ty,$alg:ident,$ctr_alg:ident,$cbc_alg:ident,$len:literal) => {
        mod $ctr {
            use super::*;
            fn setup(size: Size) -> (Ctx, Buf) {
                let mut expected = size.zeros();
                rind::cipher::AesCtr::<$rind_alg, 128>::new(&[0; $len])
                    .apply_keystream(
                        rind::cipher::CtrNonce::assume_unique_for_key([0; 16]),
                        &mut expected,
                    )
                    .unwrap();
                let mut data = (Ctx::new(b::$ctr_alg, &[0; $len], true), size.zeros());
                // Twice, so a restart must also reset any partial-block state.
                for _ in 0..2 {
                    boringssl(&mut data);
                    assert_eq!(data.1, expected);
                    data.1.fill(0);
                }
                data
            }
            #[swole::bench(args = SIZES,setup = setup)]
            fn boringssl((ctx, buf): &mut (Ctx, Buf)) {
                ctx.restart();
                let data = buf.as_mut_ptr();
                let mut n = 0;
                // SAFETY: CTR's block size is one, so Update writes exactly the input's
                // length, in place, which it supports.
                unsafe {
                    assert_eq!(
                        b::EVP_EncryptUpdate(
                            ctx.0,
                            data,
                            &mut n,
                            data,
                            buf.len().try_into().unwrap()
                        ),
                        1
                    );
                }
            }
        }
        mod $key {
            mod boringssl {
                use super::super::*;
                const KEY: [u8; $len] = [0; $len];
                fn decrypting(key: &[u8; $len], iv: *const u8) -> StackCtx {
                    let mut ctx = StackCtx::new();
                    // SAFETY: an initialized context, a full-length key and a null or
                    // 16-byte IV. Init expands the key into the context's schedule.
                    unsafe {
                        assert_eq!(
                            b::EVP_DecryptInit_ex(
                                ctx.0.as_mut_ptr(),
                                b::$cbc_alg(),
                                std::ptr::null_mut(),
                                key.as_ptr(),
                                iv
                            ),
                            1
                        );
                    }
                    ctx
                }
                fn setup() {
                    let mut ct = vec![0; 32];
                    rind::cipher::AesCbcEncryptingKey::<$rind_alg>::new(&KEY)
                        .encrypt(rind::cipher::CbcIv::assume_unpredictable([0; 16]), &mut ct)
                        .unwrap();
                    let mut ctx = decrypting(&KEY, [0; 16].as_ptr());
                    let mut out = [1; 16];
                    let mut n = 0;
                    // SAFETY: one full block under a zero IV. Without padding, Update
                    // emits it rather than holding it back for Final.
                    unsafe {
                        assert_eq!(b::EVP_CIPHER_CTX_set_padding(ctx.0.as_mut_ptr(), 0), 1);
                        assert_eq!(
                            b::EVP_DecryptUpdate(
                                ctx.0.as_mut_ptr(),
                                out.as_mut_ptr(),
                                &mut n,
                                ct.as_ptr(),
                                16
                            ),
                            1
                        );
                    }
                    assert_eq!(n, 16);
                    assert_eq!(out, [0; 16]);
                }
                #[swole::bench(setup = setup)]
                fn decrypt(_: &()) {
                    drop(decrypting(std::hint::black_box(&KEY), std::ptr::null()));
                }
            }
        }
    };
}
#[cfg(unix)]
mod chacha20 {
    use super::*;
    fn setup(size: Size) -> Buf {
        let mut buf = size.zeros();
        let mut expected = size.zeros();
        rind::cipher::ChaCha20::new(&[7; 32])
            .apply_keystream(
                rind::cipher::ChaChaNonce::assume_unique_for_key([9; 12], 0),
                &mut expected,
            )
            .unwrap();
        boringssl(&mut buf);
        assert_eq!(buf, expected);
        buf
    }
    #[swole::bench(args = SIZES,setup = setup)]
    fn boringssl(buf: &mut Buf) {
        // SAFETY: matching key and nonce sizes with in-place input and output.
        unsafe {
            b::CRYPTO_chacha_20(
                buf.as_mut_ptr(),
                buf.as_ptr(),
                buf.len(),
                [7; 32].as_ptr(),
                [9; 12].as_ptr(),
                0,
            )
        }
    }
}
#[cfg(unix)]
mod quic_header_protection {
    use super::*;
    const SAMPLE: [u8; 16] = [0x5a; 16];
    macro_rules! hp {
        ($name:ident,$alg:ident,$len:literal,$ecb:expr) => {
            mod $name {
                use super::*;
                fn setup() -> Option<Ctx> {
                    use rind::aead::quic::HeaderProtectionKey;
                    let ecb: Option<Cipher> = $ecb;
                    let key = ecb.map(|ecb| {
                        let ctx = Ctx::new(ecb, &[0; $len], true);
                        // SAFETY: a keyed context.
                        assert_eq!(unsafe { b::EVP_CIPHER_CTX_set_padding(ctx.0, 0) }, 1);
                        ctx
                    });
                    assert_eq!(
                        boringssl(&key),
                        HeaderProtectionKey::<rind::aead::$alg>::new(&[0; $len]).mask(&SAMPLE)
                    );
                    key
                }
                #[swole::bench(setup = setup)]
                fn boringssl(key: &Option<Ctx>) -> [u8; 5] {
                    let mut out = [0; 16];
                    // SAFETY: ECB without padding writes the one sample block. ChaCha
                    // reads the last 12 sample bytes as nonce and emits five mask bytes.
                    unsafe {
                        if let Some(key) = key {
                            let mut n = 0;
                            assert_eq!(
                                b::EVP_EncryptUpdate(
                                    key.0,
                                    out.as_mut_ptr(),
                                    &mut n,
                                    SAMPLE.as_ptr(),
                                    16
                                ),
                                1
                            );
                        } else {
                            b::CRYPTO_chacha_20(
                                out.as_mut_ptr(),
                                [0; 5].as_ptr(),
                                5,
                                [0; 32].as_ptr(),
                                SAMPLE[4..].as_ptr(),
                                u32::from_le_bytes(SAMPLE[..4].try_into().unwrap()),
                            )
                        }
                    }
                    out[..5].try_into().unwrap()
                }
            }
        };
    }
    hp!(aes128, Aes128Gcm, 16, Some(b::EVP_aes_128_ecb));
    hp!(aes256, Aes256Gcm, 32, Some(b::EVP_aes_256_ecb));
    hp!(chacha20, ChaCha20Poly1305, 32, None);
}
#[cfg(unix)]
aes_rows!(
    aes128_ctr,
    aes128_cbc_key,
    rind::cipher::Aes128,
    AES_128,
    EVP_aes_128_ctr,
    EVP_aes_128_cbc,
    16
);
#[cfg(unix)]
cbc!(
    aes128_cbc_encrypt,
    rind::cipher::Aes128,
    AES_128,
    EVP_aes_128_cbc,
    16,
    true
);
#[cfg(unix)]
cbc!(
    aes128_cbc_decrypt,
    rind::cipher::Aes128,
    AES_128,
    EVP_aes_128_cbc,
    16,
    false
);
#[cfg(unix)]
aes_rows!(
    aes192_ctr,
    aes192_cbc_key,
    rind::cipher::Aes192,
    AES_192,
    EVP_aes_192_ctr,
    EVP_aes_192_cbc,
    24
);
#[cfg(unix)]
cbc!(
    aes192_cbc_encrypt,
    rind::cipher::Aes192,
    AES_192,
    EVP_aes_192_cbc,
    24,
    true
);
#[cfg(unix)]
cbc!(
    aes192_cbc_decrypt,
    rind::cipher::Aes192,
    AES_192,
    EVP_aes_192_cbc,
    24,
    false
);
#[cfg(unix)]
aes_rows!(
    aes256_ctr,
    aes256_cbc_key,
    rind::cipher::Aes256,
    AES_256,
    EVP_aes_256_ctr,
    EVP_aes_256_cbc,
    32
);
#[cfg(unix)]
cbc!(
    aes256_cbc_encrypt,
    rind::cipher::Aes256,
    AES_256,
    EVP_aes_256_cbc,
    32,
    true
);
#[cfg(unix)]
cbc!(
    aes256_cbc_decrypt,
    rind::cipher::Aes256,
    AES_256,
    EVP_aes_256_cbc,
    32,
    false
);
