// boring-sys emits link paths its build lacks; see UPSTREAM.md "boring-sys emits link search paths its build does not create".
#![cfg_attr(target_os = "macos", allow(linker_messages))]
#[cfg(unix)]
use boring_sys as b;

fn main() {
    #[cfg(unix)]
    swole::main();
}
#[cfg(unix)]
#[path = "support/aes.rs"]
mod aes;
#[cfg(unix)]
use rind_bench_common::{Buf, SIZES, Size};
#[cfg(unix)]
struct Cbc(*mut b::EVP_CIPHER_CTX);
#[cfg(unix)]
impl Drop for Cbc {
    fn drop(&mut self) {
        // SAFETY: the context is owned only by this wrapper.
        unsafe { b::EVP_CIPHER_CTX_free(self.0) }
    }
}
#[cfg(unix)]
impl Cbc {
    fn new(key: &[u8], encrypt: bool) -> Self {
        // SAFETY: select by key length. Init copies the key and IV.
        unsafe {
            let alg = match key.len() {
                16 => b::EVP_aes_128_cbc(),
                24 => b::EVP_aes_192_cbc(),
                32 => b::EVP_aes_256_cbc(),
                _ => unreachable!(),
            };
            let ctx = b::EVP_CIPHER_CTX_new();
            assert!(!ctx.is_null());
            assert_eq!(
                b::EVP_CipherInit_ex(
                    ctx,
                    alg,
                    std::ptr::null_mut(),
                    key.as_ptr(),
                    [0; 16].as_ptr(),
                    encrypt.into()
                ),
                1
            );
            Self(ctx)
        }
    }
    fn run(&mut self, input: &[u8], out: &mut [u8]) -> usize {
        assert!(out.len() >= input.len() + 16);
        out[..input.len()].copy_from_slice(input);
        let mut len = 0;
        let mut last = 0;
        // SAFETY: reinitialize the IV only. A full extra block fits after input,
        // and Update supports exact aliasing on the first chunk.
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
            assert_eq!(
                b::EVP_CipherUpdate(
                    self.0,
                    out.as_mut_ptr(),
                    &mut len,
                    out.as_ptr(),
                    input.len().try_into().unwrap()
                ),
                1
            );
            assert_eq!(
                b::EVP_CipherFinal_ex(self.0, out[len as usize..].as_mut_ptr(), &mut last),
                1
            );
        }
        (len + last) as usize
    }
}
#[cfg(unix)]
macro_rules! cbc {
    ($name:ident,$alg:ident,$len:literal,$enc:literal) => {
        mod $name {
            use super::*;
            type Input = (Cbc, Vec<u8>, Vec<u8>);
            fn setup(size: Size) -> Input {
                use rind::cipher::*;
                let key = [0; $len];
                let pt = vec![0; size.len];
                let mut ct = pt.clone();
                AesCbcEncryptingKey::new(&$alg, &key)
                    .unwrap()
                    .encrypt(CbcIv::assume_unpredictable([0; 16]), &mut ct)
                    .unwrap();
                let (input, expected) = if $enc { (pt, ct) } else { (ct, pt) };
                let mut data = (Cbc::new(&key, $enc), input, vec![0; size.len + 32]);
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
#[cfg(unix)]
macro_rules! aes_rows {
    ($ctr:ident,$key:ident,$alg:ident,$len:literal) => {
        mod $ctr {
            use super::*;
            fn setup(size: Size) -> (b::AES_KEY, Buf) {
                let mut data = (aes::schedule(&[0; $len], false), size.zeros());
                let mut expected = size.zeros();
                rind::cipher::AesCtr::new(&rind::cipher::$alg, &[0; $len], 128)
                    .unwrap()
                    .apply_keystream(&[0; 16], &mut expected)
                    .unwrap();
                boringssl(&mut data);
                assert_eq!(data.1, expected);
                data
            }
            #[swole::bench(args = SIZES,setup = setup)]
            fn boringssl((key, buf): &mut (b::AES_KEY, Buf)) {
                // SAFETY: in-place CTR with a fresh counter and whole-block scratch.
                unsafe {
                    b::AES_ctr128_encrypt(
                        buf.as_ptr(),
                        buf.as_mut_ptr(),
                        buf.len(),
                        key,
                        [0; 16].as_mut_ptr(),
                        [0; 16].as_mut_ptr(),
                        &mut 0,
                    )
                }
            }
        }
        mod $key {
            mod boringssl {
                use super::super::*;
                fn setup() {
                    let mut ct = vec![0; 32];
                    rind::cipher::AesCbcEncryptingKey::new(&rind::cipher::$alg, &[0; $len])
                        .unwrap()
                        .encrypt(rind::cipher::CbcIv::assume_unpredictable([0; 16]), &mut ct)
                        .unwrap();
                    let key = aes::schedule(&[0; $len], true);
                    let mut out = [1; 16];
                    // SAFETY: one full block, a live decryption schedule and a zero IV.
                    // The first CBC block then decrypts directly to the plaintext.
                    unsafe { b::AES_decrypt(ct.as_ptr(), out.as_mut_ptr(), &key) }
                    assert_eq!(out, [0; 16]);
                }
                #[swole::bench(setup = setup)]
                fn decrypt(_: &()) {
                    std::hint::black_box(aes::schedule(std::hint::black_box(&[0; $len]), true));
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
            .apply_keystream(&[9; 12], 0, &mut expected)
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
        ($name:ident,$alg:ident,$len:literal,$aes:literal) => {
            mod $name {
                use super::*;
                fn setup() -> Option<b::AES_KEY> {
                    use rind::aead::quic::*;
                    let key = $aes.then(|| aes::schedule(&[0; $len], false));
                    assert_eq!(
                        boringssl(&key),
                        HeaderProtectionKey::new(&$alg, &[0; $len])
                            .unwrap()
                            .mask(&SAMPLE)
                    );
                    key
                }
                #[swole::bench(setup = setup)]
                fn boringssl(key: &Option<b::AES_KEY>) -> [u8; 5] {
                    let mut out = [0; 16];
                    // SAFETY: AES reads and writes a block. ChaCha reads the last
                    // 12 sample bytes as nonce and emits the five mask bytes.
                    unsafe {
                        if let Some(key) = key {
                            b::AES_encrypt(SAMPLE.as_ptr(), out.as_mut_ptr(), key)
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
    hp!(aes128, AES_128, 16, true);
    hp!(aes256, AES_256, 32, true);
    hp!(chacha20, CHACHA20, 32, false);
}
#[cfg(unix)]
aes_rows!(aes128_ctr, aes128_cbc_key, AES_128, 16);
#[cfg(unix)]
cbc!(aes128_cbc_encrypt, AES_128, 16, true);
#[cfg(unix)]
cbc!(aes128_cbc_decrypt, AES_128, 16, false);
#[cfg(unix)]
aes_rows!(aes192_ctr, aes192_cbc_key, AES_192, 24);
#[cfg(unix)]
cbc!(aes192_cbc_encrypt, AES_192, 24, true);
#[cfg(unix)]
cbc!(aes192_cbc_decrypt, AES_192, 24, false);
#[cfg(unix)]
aes_rows!(aes256_ctr, aes256_cbc_key, AES_256, 32);
#[cfg(unix)]
cbc!(aes256_cbc_encrypt, AES_256, 32, true);
#[cfg(unix)]
cbc!(aes256_cbc_decrypt, AES_256, 32, false);
