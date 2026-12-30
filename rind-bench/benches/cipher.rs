use std::hint::black_box;

use rind_bench_common::{Buf, Dit, SIZES, Size, dit};

const IV: [u8; 16] = [0; 16];

struct Cipher<K> {
    key: K,
    buf: Buf,
}

macro_rules! ctr {
    ($module:ident, $a:ty, $len:literal, $aws_alg:ident) => {
        mod $module {
            use swole::bench;

            use super::*;

            const KEY: [u8; $len] = [0; $len];

            fn aws_ctr(size: Size) -> Cipher<aws_lc_rs::cipher::EncryptingKey> {
                use aws_lc_rs::cipher::{EncryptingKey, UnboundCipherKey};
                let key = UnboundCipherKey::new(&aws_lc_rs::cipher::$aws_alg, &KEY).unwrap();
                Cipher {
                    key: EncryptingKey::ctr(key).unwrap(),
                    buf: size.zeros(),
                }
            }

            #[bench(args = SIZES, setup = aws_ctr)]
            fn aws_lc_rs(c: &mut Cipher<aws_lc_rs::cipher::EncryptingKey>) {
                use aws_lc_rs::cipher::EncryptionContext;
                black_box(
                    c.key
                        .less_safe_encrypt(&mut c.buf, EncryptionContext::Iv128(IV.into()))
                        .unwrap(),
                );
            }

            fn rind_ctr(size: Size) -> Dit<Cipher<rind::cipher::AesCtr<$a, 128>>> {
                Dit::hold(Cipher {
                    key: rind::cipher::AesCtr::<$a, 128>::new(&KEY),
                    buf: size.zeros(),
                })
            }

            #[bench(args = SIZES, setup = rind_ctr)]
            fn rind(c: &mut Dit<Cipher<rind::cipher::AesCtr<$a, 128>>>) {
                let c = &mut **c;
                c.key
                    .apply_keystream(
                        rind::cipher::CtrNonce::assume_unique_for_key(IV),
                        &mut c.buf,
                    )
                    .unwrap();
            }

            fn vg_ctr(size: Size) -> Dit<Buf> {
                use verified_garbage::cipher::aes::AesCtr;
                let mut expect = size.zeros();
                rind::cipher::AesCtr::<$a, 128>::new(&KEY)
                    .apply_keystream(
                        rind::cipher::CtrNonce::assume_unique_for_key(IV),
                        &mut expect,
                    )
                    .unwrap();
                let mut got = size.zeros();
                AesCtr::new(&KEY, &IV)
                    .unwrap()
                    .apply_keystream_final(&mut got);
                assert_eq!(got, expect);
                Dit::hold(size.zeros())
            }

            #[bench(args = SIZES, setup = vg_ctr)]
            fn verified_garbage(buf: &mut [u8]) {
                use verified_garbage::cipher::aes::AesCtr;
                AesCtr::new(&KEY, &IV).unwrap().apply_keystream_final(buf)
            }
        }
    };
}

ctr!(aes128_ctr, rind::cipher::Aes128, 16, AES_128);
ctr!(aes192_ctr, rind::cipher::Aes192, 24, AES_192);
ctr!(aes256_ctr, rind::cipher::Aes256, 32, AES_256);

macro_rules! cbc {
    ($module:ident, $a:ty, $len:literal, $aws_alg:ident, $encrypt:literal) => {
        mod $module {
            use swole::bench;

            use super::*;
            const KEY: [u8; $len] = [0; $len];

            struct Keys {
                enc: rind::cipher::AesCbcEncryptingKey<$a>,
                dec: rind::cipher::AesCbcDecryptingKey<$a>,
                input: Vec<u8>,
                buf: Vec<u8>,
            }

            fn setup(size: Size) -> Dit<Keys> {
                let enc = rind::cipher::AesCbcEncryptingKey::<$a>::new(&KEY);
                let dec = rind::cipher::AesCbcDecryptingKey::<$a>::new(&KEY);
                let mut input = vec![0; size.len];
                if !$encrypt {
                    enc.encrypt(rind::cipher::CbcIv::assume_unpredictable(IV), &mut input)
                        .unwrap();
                }
                Dit::hold(Keys {
                    enc,
                    dec,
                    input,
                    buf: Vec::with_capacity(size.len + 16),
                })
            }

            #[bench(args = SIZES, setup = setup)]
            fn rind(c: &mut Dit<Keys>) {
                let c = &mut **c;
                c.buf.clear();
                c.buf.extend_from_slice(&c.input);
                if $encrypt {
                    c.enc
                        .encrypt(rind::cipher::CbcIv::assume_unpredictable(IV), &mut c.buf)
                        .unwrap();
                } else {
                    c.dec.decrypt(&IV, &mut c.buf).unwrap();
                }
                black_box(&c.buf);
            }

            fn aws_setup(size: Size) -> AwsCbc {
                let mut c = aws_cbc_setup::<$len>(size);
                if !$encrypt {
                    aws_cbc_run(&mut c, true);
                    std::mem::swap(&mut c.input, &mut c.buf);
                    c.buf.clear();
                }
                c
            }

            #[bench(args = SIZES, setup = aws_setup)]
            fn aws_lc_rs(c: &mut AwsCbc) {
                aws_cbc_run(c, $encrypt);
            }

            fn vg_setup(size: Size) -> Dit<VgCbc> {
                let mut input = vec![0; size.len];
                if !$encrypt {
                    let plain = input;
                    input = Vec::with_capacity(size.len + 16);
                    vg_cbc_run(&KEY, true, &plain, &mut input);
                }
                let mut expected = input.clone();
                if $encrypt {
                    rind::cipher::AesCbcEncryptingKey::<$a>::new(&KEY)
                        .encrypt(rind::cipher::CbcIv::assume_unpredictable(IV), &mut expected)
                        .unwrap();
                } else {
                    let n = rind::cipher::AesCbcDecryptingKey::<$a>::new(&KEY)
                        .decrypt(&IV, &mut expected)
                        .unwrap()
                        .len();
                    expected.truncate(n);
                }
                let mut buf = Vec::with_capacity(size.len + 16);
                vg_cbc_run(&KEY, $encrypt, &input, &mut buf);
                assert_eq!(buf, expected);
                Dit::hold(VgCbc { input, buf })
            }

            #[bench(args = SIZES, setup = vg_setup)]
            fn verified_garbage(c: &mut Dit<VgCbc>) {
                let c = &mut **c;
                vg_cbc_run(&KEY, $encrypt, &c.input, &mut c.buf);
            }
        }
    };
}

cbc!(aes128_cbc_encrypt, rind::cipher::Aes128, 16, AES_128, true);
cbc!(aes128_cbc_decrypt, rind::cipher::Aes128, 16, AES_128, false);
cbc!(aes192_cbc_encrypt, rind::cipher::Aes192, 24, AES_192, true);
cbc!(aes192_cbc_decrypt, rind::cipher::Aes192, 24, AES_192, false);
cbc!(aes256_cbc_encrypt, rind::cipher::Aes256, 32, AES_256, true);
cbc!(aes256_cbc_decrypt, rind::cipher::Aes256, 32, AES_256, false);

struct AwsCbc {
    enc: aws_lc_rs::cipher::PaddedBlockEncryptingKey,
    dec: aws_lc_rs::cipher::PaddedBlockDecryptingKey,
    input: Vec<u8>,
    buf: Vec<u8>,
}

fn aws_cbc_setup<const N: usize>(size: Size) -> AwsCbc {
    use aws_lc_rs::cipher::{
        AES_128, AES_192, AES_256, PaddedBlockDecryptingKey, PaddedBlockEncryptingKey,
        UnboundCipherKey,
    };
    let algorithm = match N {
        16 => &AES_128,
        24 => &AES_192,
        _ => &AES_256,
    };
    let key = || UnboundCipherKey::new(algorithm, &[0; N]).unwrap();
    let enc = PaddedBlockEncryptingKey::cbc_pkcs7(key()).unwrap();
    let dec = PaddedBlockDecryptingKey::cbc_pkcs7(key()).unwrap();
    AwsCbc {
        enc,
        dec,
        input: vec![0; size.len],
        buf: Vec::with_capacity(size.len + 16),
    }
}

fn aws_cbc_run(c: &mut AwsCbc, encrypt: bool) {
    use aws_lc_rs::cipher::{DecryptionContext, EncryptionContext};
    c.buf.clear();
    c.buf.extend_from_slice(&c.input);
    if encrypt {
        c.enc
            .less_safe_encrypt(&mut c.buf, EncryptionContext::Iv128(IV.into()))
            .unwrap();
    } else {
        c.dec
            .decrypt(&mut c.buf, DecryptionContext::Iv128(IV.into()))
            .unwrap();
    }
    black_box(&c.buf);
}

struct VgCbc {
    input: Vec<u8>,
    buf: Vec<u8>,
}

fn vg_cbc_run(key: &[u8], encrypt: bool, input: &[u8], buf: &mut Vec<u8>) {
    use verified_garbage::cipher::aes::{AesCbcDecryptor, AesCbcEncryptor};
    buf.clear();
    buf.extend_from_slice(input);
    if encrypt {
        let size = input.len();
        let pad = 16 - size % 16;
        buf.resize(size + pad, pad as u8);
        AesCbcEncryptor::new(key, &IV)
            .unwrap()
            .encrypt(buf)
            .unwrap();
    } else {
        AesCbcDecryptor::new(key, &IV)
            .unwrap()
            .decrypt(buf)
            .unwrap();
        let last = &buf[buf.len() - 16..];
        let pad = last[15];
        let mut bad = u8::from(pad == 0) | u8::from(pad > 16);
        for (i, &byte) in last.iter().enumerate() {
            bad |= u8::from(15 - i < usize::from(pad)) & u8::from(byte != pad);
        }
        assert_eq!(bad, 0);
        buf.truncate(buf.len() - usize::from(pad));
    }
}

macro_rules! cbc_key_bench {
    ($module:ident, $a:ty, $len:literal, $aws_alg:ident) => {
        mod $module {
            use super::{Dit, dit};

            const KEY: [u8; $len] = [0; $len];

            mod aws_lc_rs {
                use std::hint::black_box;

                use swole::bench;

                use super::KEY;
                #[bench]
                fn decrypt() {
                    use ::aws_lc_rs::cipher::{PaddedBlockDecryptingKey, UnboundCipherKey};
                    let key =
                        UnboundCipherKey::new(&::aws_lc_rs::cipher::$aws_alg, black_box(&KEY))
                            .unwrap();
                    black_box(PaddedBlockDecryptingKey::cbc_pkcs7(key).unwrap());
                }
            }

            mod rind {
                use std::hint::black_box;

                use swole::bench;

                use super::{Dit, KEY, dit};
                #[bench(setup = dit)]
                fn decrypt(_: &Dit<()>) {
                    black_box(::rind::cipher::AesCbcDecryptingKey::<$a>::new(black_box(
                        &KEY,
                    )));
                }
            }
        }
    };
}

cbc_key_bench!(aes128_cbc_key, ::rind::cipher::Aes128, 16, AES_128);
cbc_key_bench!(aes192_cbc_key, ::rind::cipher::Aes192, 24, AES_192);
cbc_key_bench!(aes256_cbc_key, ::rind::cipher::Aes256, 32, AES_256);

mod chacha20 {
    use swole::bench;

    use super::*;
    const KEY: [u8; 32] = [7; 32];
    const NONCE: [u8; 12] = [9; 12];

    fn setup(size: Size) -> Dit<Cipher<rind::cipher::ChaCha20>> {
        Dit::hold(Cipher {
            key: rind::cipher::ChaCha20::new(&KEY),
            buf: size.zeros(),
        })
    }

    #[bench(args = SIZES, setup = setup)]
    fn rind(c: &mut Dit<Cipher<rind::cipher::ChaCha20>>) {
        let c = &mut **c;
        c.key
            .apply_keystream(
                rind::cipher::ChaChaNonce::assume_unique_for_key(NONCE, 0),
                &mut c.buf,
            )
            .unwrap();
        black_box(&c.buf);
    }

    type Vg = (verified_garbage::cipher::chacha20::ChaCha20, [u8; 16]);

    fn vg_setup(size: Size) -> Dit<Cipher<Vg>> {
        use verified_garbage::cipher::chacha20::ChaCha20;
        let mut counter_nonce = [0u8; 16];
        counter_nonce[4..].copy_from_slice(&NONCE);
        let mut expect = size.zeros();
        rind::cipher::ChaCha20::new(&KEY)
            .apply_keystream(
                rind::cipher::ChaChaNonce::assume_unique_for_key(NONCE, 0),
                &mut expect,
            )
            .unwrap();
        let mut cipher = ChaCha20::new(&KEY, &counter_nonce);
        let mut got = size.zeros();
        cipher.apply_keystream(&mut got);
        assert_eq!(got, expect);
        Dit::hold(Cipher {
            key: (cipher, counter_nonce),
            buf: size.zeros(),
        })
    }

    #[bench(args = SIZES, setup = vg_setup)]
    fn verified_garbage(c: &mut Dit<Cipher<Vg>>) {
        let c = &mut **c;
        let (cipher, counter_nonce) = &mut c.key;
        cipher.reset_nonce(counter_nonce);
        cipher.apply_keystream(&mut c.buf);
    }
}

/// The QUIC header protection mask: one cipher call on a 16-byte sample.
mod quic_header_protection {
    use super::*;

    const SAMPLE: [u8; 16] = [0x5a; 16];

    /// verified-garbage's mask. As rustls does, the AES key is expanded
    /// once; ChaCha20 takes the sample as its counter and nonce, so each
    /// mask starts a cipher.
    struct VgMask {
        aes: Option<verified_garbage::cipher::aes::AesEcb>,
        chacha: [u8; 32],
    }

    impl VgMask {
        /// The mask for `key`, an AES one or else ChaCha20's, after checking it
        /// matches rind's.
        fn new<A: rind::aead::quic::QuicAlgorithm>(key: &A::KeyBytes, aes: bool) -> Self {
            use verified_garbage::cipher::aes::AesEcb;
            let mut chacha = [0u8; 32];
            let bytes = key.as_ref();
            chacha[..bytes.len()].copy_from_slice(bytes);
            let vg = Self {
                aes: aes.then(|| AesEcb::new(bytes).unwrap()),
                chacha,
            };
            let expect = rind::aead::quic::HeaderProtectionKey::<A>::new(key).mask(&SAMPLE);
            assert_eq!(vg.mask(), expect);
            vg
        }

        fn mask(&self) -> [u8; 5] {
            use verified_garbage::cipher::chacha20::ChaCha20;
            let mut mask = [0u8; 5];
            match &self.aes {
                Some(aes) => {
                    let mut block = SAMPLE;
                    aes.encrypt(&mut block).unwrap();
                    mask.copy_from_slice(&block[..5]);
                }
                None => ChaCha20::new(&self.chacha, &SAMPLE).apply_keystream(&mut mask),
            }
            mask
        }
    }

    macro_rules! hp {
        ($len:literal, $alg:ident, $rind:ident, $aes:literal) => {
            const KEY: [u8; $len] = [0; $len];

            fn ring_key() -> ring::aead::quic::HeaderProtectionKey {
                ring::aead::quic::HeaderProtectionKey::new(&ring::aead::quic::$alg, &KEY).unwrap()
            }

            #[bench(setup = ring_key)]
            fn ring(key: &ring::aead::quic::HeaderProtectionKey) -> [u8; 5] {
                key.new_mask(&SAMPLE).unwrap()
            }

            fn aws_key() -> aws_lc_rs::aead::quic::HeaderProtectionKey {
                aws_lc_rs::aead::quic::HeaderProtectionKey::new(&aws_lc_rs::aead::quic::$alg, &KEY)
                    .unwrap()
            }

            #[bench(setup = aws_key)]
            fn aws_lc_rs(key: &aws_lc_rs::aead::quic::HeaderProtectionKey) -> [u8; 5] {
                key.new_mask(&SAMPLE).unwrap()
            }

            fn rind_key() -> Dit<rind::aead::quic::HeaderProtectionKey<rind::aead::$rind>> {
                Dit::hold(rind::aead::quic::HeaderProtectionKey::new(&KEY))
            }

            #[bench(setup = rind_key)]
            fn rind(
                key: &Dit<rind::aead::quic::HeaderProtectionKey<rind::aead::$rind>>,
            ) -> [u8; 5] {
                key.mask(&SAMPLE)
            }

            fn vg_key() -> Dit<VgMask> {
                Dit::hold(VgMask::new::<rind::aead::$rind>(&KEY, $aes))
            }

            #[bench(setup = vg_key)]
            fn verified_garbage(vg: &VgMask) -> [u8; 5] {
                vg.mask()
            }
        };
    }

    mod aes128 {
        use swole::bench;

        use super::*;
        hp!(16, AES_128, Aes128Gcm, true);
    }

    mod aes256 {
        use swole::bench;

        use super::*;
        hp!(32, AES_256, Aes256Gcm, true);
    }

    mod chacha20 {
        use swole::bench;

        use super::*;
        hp!(32, CHACHA20, ChaCha20Poly1305, false);
    }
}

fn main() {
    swole::main();
}
