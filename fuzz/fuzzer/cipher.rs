//! The bare ciphers against aws-lc's and RustCrypto's: the AES block, AES-CTR
//! with any counter width, ChaCha20 from any block, and QUIC header
//! protection.
//!
//! aws-lc-rs's CTR counts over the whole block, so a narrower counter's
//! keystream is aws-lc-rs's AES on each counter block the width allows, and
//! RustCrypto's AES on the same blocks, beside RustCrypto's CTR for the
//! widths it has. aws-lc-rs has no bare ChaCha20, so that calls aws-lc
//! directly, and RustCrypto's ChaCha20 core, since its stream refuses to
//! reach the last block.

use ::aes::cipher::{BlockCipherEncrypt, KeyInit, KeyIvInit, StreamCipher, StreamCipherCore};
use aws_lc_rs::aead::quic;
use aws_lc_rs::cipher::{EncryptingKey, EncryptionContext, UnboundCipherKey};
use libfuzzer_sys::{arbitrary, arbitrary::Arbitrary};
use rind::cipher::{Aes, Aes128, Aes192, Aes256, AesCtr, ChaCha20, ChaChaNonce, CtrNonce};

use crate::aes_oracle::rustcrypto_aes;

#[derive(Arbitrary, Debug)]
pub(super) enum Input {
    AesBlock {
        key: AesKey,
        block: [u8; 16],
    },
    AesCtr {
        key: AesKey,
        counter_bits: CounterBits,
        counter_block: [u8; 16],
        message: Vec<u8>,
    },
    ChaCha20 {
        key: [u8; 32],
        nonce: [u8; 12],
        counter: u32,
        message: Vec<u8>,
    },
    QuicHeaderProtection {
        algorithm: Quic,
        key: [u8; 32],
        sample: [u8; 16],
    },
}

#[derive(Arbitrary, Debug, Clone, Copy)]
pub(super) enum CounterBits {
    One,
    Eight,
    Sixteen,
    ThirtyTwo,
    FortyEight,
    SixtyFour,
    OneTwentyEight,
}

impl CounterBits {
    fn value(self) -> u8 {
        match self {
            Self::One => 1,
            Self::Eight => 8,
            Self::Sixteen => 16,
            Self::ThirtyTwo => 32,
            Self::FortyEight => 48,
            Self::SixtyFour => 64,
            Self::OneTwentyEight => 128,
        }
    }
}

#[derive(Arbitrary, Debug)]
pub(super) enum AesKey {
    Aes128([u8; 16]),
    Aes192([u8; 24]),
    Aes256([u8; 32]),
}

impl AesKey {
    fn bytes(&self) -> &[u8] {
        match self {
            Self::Aes128(key) => key,
            Self::Aes192(key) => key,
            Self::Aes256(key) => key,
        }
    }

    /// aws-lc-rs's AES in ECB mode, the bare block cipher.
    fn theirs(&self) -> EncryptingKey {
        use aws_lc_rs::cipher::{AES_128, AES_192, AES_256};
        let key = match self {
            Self::Aes128(key) => UnboundCipherKey::new(&AES_128, key),
            Self::Aes192(key) => UnboundCipherKey::new(&AES_192, key),
            Self::Aes256(key) => UnboundCipherKey::new(&AES_256, key),
        };
        EncryptingKey::ecb(key.unwrap()).unwrap()
    }
}

#[derive(Arbitrary, Debug)]
pub(super) enum Quic {
    Aes128,
    Aes256,
    ChaCha20,
}

pub(super) fn check(input: Input) {
    match input {
        Input::AesBlock { key, block } => {
            let mut ours = block;
            match key {
                AesKey::Aes128(key) => Aes::<Aes128>::new(&key).encrypt_block(&mut ours),
                AesKey::Aes192(key) => Aes::<Aes192>::new(&key).encrypt_block(&mut ours),
                AesKey::Aes256(key) => Aes::<Aes256>::new(&key).encrypt_block(&mut ours),
            }
            let mut theirs = block;
            key.theirs()
                .less_safe_encrypt(&mut theirs, EncryptionContext::None)
                .unwrap();
            assert_eq!(ours, theirs);
            assert_eq!(&ours[..], rustcrypto_blocks(&key, &block));
        }
        Input::AesCtr {
            key,
            counter_bits,
            counter_block,
            message,
        } => aes_ctr(&key, counter_bits, &counter_block, message),
        Input::ChaCha20 {
            key,
            nonce,
            counter,
            message,
        } => {
            let mut ours = message.clone();
            let result = ChaCha20::new(&key).apply_keystream(
                ChaChaNonce::assume_unique_for_key(nonce, counter),
                &mut ours,
            );
            // aws-lc wraps the counter, which would repeat keystream.
            let blocks = message.len().div_ceil(64) as u64;
            if u64::from(counter) + blocks > 1 << 32 {
                assert_eq!(result, Err(rind::Error::WrongLength));
                assert_eq!(ours, message);
                return;
            }
            result.unwrap();
            let mut theirs = vec![0; message.len()];
            // SAFETY: `theirs` and `message` are `message.len()` bytes, and the
            // key and nonce are 32 and 12.
            unsafe {
                aws_lc_sys::CRYPTO_chacha_20(
                    theirs.as_mut_ptr(),
                    message.as_ptr(),
                    message.len(),
                    key.as_ptr(),
                    nonce.as_ptr(),
                    counter,
                );
            }
            assert_eq!(ours, theirs);
            let keystream = rustcrypto_chacha20(&key, &nonce, counter, message.len());
            let independent: Vec<u8> = message.iter().zip(&keystream).map(|(m, k)| m ^ k).collect();
            assert_eq!(ours, independent);
            let mut streamed = message.clone();
            let chacha = ChaCha20::new(&key);
            let mut cursor = chacha.stream(ChaChaNonce::assume_unique_for_key(nonce, counter));
            let mut offset = 0;
            for width in [1, 3, 29, 67, 11].into_iter().cycle() {
                if offset == streamed.len() {
                    break;
                }
                let end = (offset + width).min(streamed.len());
                cursor.apply_keystream(&mut streamed[offset..end]).unwrap();
                offset = end;
            }
            assert_eq!(streamed, ours);
        }
        Input::QuicHeaderProtection {
            algorithm,
            key,
            sample,
        } => {
            use rind::aead::quic::{HeaderProtectionKey, QuicAlgorithm};
            use rind::aead::{Aes128Gcm, Aes256Gcm, ChaCha20Poly1305};
            fn mask<A: QuicAlgorithm<KeyBytes: for<'a> TryFrom<&'a [u8]>>>(
                key: &[u8; 32],
                sample: &[u8; 16],
            ) -> [u8; 5] {
                let key = key[..A::KEY_LEN].try_into().ok().unwrap();
                HeaderProtectionKey::<A>::new(&key).mask(sample)
            }
            let (chacha, mask, theirs) = match algorithm {
                Quic::Aes128 => (false, mask::<Aes128Gcm>(&key, &sample), &quic::AES_128),
                Quic::Aes256 => (false, mask::<Aes256Gcm>(&key, &sample), &quic::AES_256),
                Quic::ChaCha20 => (
                    true,
                    mask::<ChaCha20Poly1305>(&key, &sample),
                    &quic::CHACHA20,
                ),
            };
            let key = &key[..theirs.key_len()];
            let wanted = quic::HeaderProtectionKey::new(theirs, key)
                .unwrap()
                .new_mask(&sample)
                .unwrap();
            assert_eq!(mask, wanted);

            // RFC 9001 section 5.4: AES encrypts the sample, and ChaCha20 takes
            // its first four bytes as the block counter and the rest as the
            // nonce.
            let independent = match chacha {
                true => {
                    let counter = u32::from_le_bytes(sample[..4].try_into().unwrap());
                    let nonce = sample[4..].try_into().unwrap();
                    rustcrypto_chacha20(key.try_into().unwrap(), nonce, counter, 5)
                }
                false => rustcrypto_aes!(key, Aes => {
                    let mut block = sample.into();
                    Aes::new_from_slice(key).unwrap().encrypt_block(&mut block);
                    block[..5].to_vec()
                }),
            };
            assert_eq!(&mask[..], &independent[..]);
        }
    }
}

/// RustCrypto's AES encryption of each block of `blocks`, whole blocks.
fn rustcrypto_blocks(key: &AesKey, blocks: &[u8]) -> Vec<u8> {
    let key = key.bytes();
    rustcrypto_aes!(key, Aes => {
        let aes = Aes::new_from_slice(key).unwrap();
        blocks
            .chunks(16)
            .flat_map(|block| {
                let mut block = <[u8; 16]>::try_from(block).unwrap().into();
                aes.encrypt_block(&mut block);
                <[u8; 16]>::from(block)
            })
            .collect()
    })
}

/// `len` bytes of RustCrypto's ChaCha20 keystream from block `counter`,
/// through its core, which reaches the last block, as its stream does not.
fn rustcrypto_chacha20(key: &[u8; 32], nonce: &[u8; 12], counter: u32, len: usize) -> Vec<u8> {
    use chacha20::{ChaChaCore, R20, variants::Ietf};
    let mut core = ChaChaCore::<R20, Ietf>::new(key.into(), nonce.into());
    core.set_block_pos(counter);
    let mut keystream = Vec::with_capacity(len.next_multiple_of(64));
    for _ in 0..len.div_ceil(64) {
        let mut block = Default::default();
        core.write_keystream_block(&mut block);
        keystream.extend_from_slice(&block);
    }
    keystream.truncate(len);
    keystream
}

/// AES-CTR counting over the rightmost `counter_bits` bits of the counter
/// block, which rind refuses outside 1 to 128 bits, and for a message that
/// would wrap the counter onto a block already used.
fn aes_ctr(key: &AesKey, counter_bits: CounterBits, counter_block: &[u8; 16], message: Vec<u8>) {
    macro_rules! apply {
        ($a:ty, $bytes:expr, $bits:literal) => {{
            let ours = AesCtr::<$a, $bits>::new($bytes);
            let mask = u128::MAX >> (128 - $bits);
            let blocks = message.len().div_ceil(16);
            let mut ours_out = message.clone();
            let result = ours.apply_keystream(
                CtrNonce::assume_unique_for_key(*counter_block),
                &mut ours_out,
            );
            let start = u128::from_be_bytes(*counter_block);
            let counter = start & mask;
            let refused = blocks.saturating_sub(1) as u128 > mask
                || counter > mask.saturating_sub(blocks.saturating_sub(1) as u128);
            if refused {
                assert_eq!(result, Err(rind::Error::WrongLength));
                assert_eq!(ours_out, message);
                let mut cursor = ours.stream(CtrNonce::assume_unique_for_key(*counter_block));
                assert_eq!(
                    cursor.apply_keystream(&mut ours_out),
                    Err(rind::Error::WrongLength)
                );
                assert_eq!(ours_out, message);
                return;
            }
            result.unwrap();

            // Each block's keystream is the counter block, its counting bits
            // advanced by the block's index, encrypted.
            let keystream: Vec<u8> = (0..blocks as u128)
                .flat_map(|i| ((start & !mask) | (start.wrapping_add(i) & mask)).to_be_bytes())
                .collect();
            let mut encrypted = keystream.clone();
            key.theirs()
                .less_safe_encrypt(&mut encrypted, EncryptionContext::None)
                .unwrap();
            let theirs: Vec<u8> = message.iter().zip(&encrypted).map(|(m, k)| m ^ k).collect();
            assert_eq!(ours_out, theirs);
            let independent: Vec<u8> = message
                .iter()
                .zip(rustcrypto_blocks(key, &keystream))
                .map(|(m, k)| m ^ k)
                .collect();
            assert_eq!(ours_out, independent);

            // RustCrypto's own CTR, for the widths it counts over.
            if matches!($bits, 32 | 64 | 128) {
                let mut independent = message.clone();
                rustcrypto_aes!($bytes, Aes => match $bits {
                    32 => ctr::Ctr32BE::<Aes>::new_from_slices($bytes, counter_block)
                        .unwrap()
                        .apply_keystream(&mut independent),
                    64 => ctr::Ctr64BE::<Aes>::new_from_slices($bytes, counter_block)
                        .unwrap()
                        .apply_keystream(&mut independent),
                    128 => ctr::Ctr128BE::<Aes>::new_from_slices($bytes, counter_block)
                        .unwrap()
                        .apply_keystream(&mut independent),
                    _ => unreachable!(),
                });
                assert_eq!(ours_out, independent);
            }
            let mut streamed = message.clone();
            let mut cursor = ours.stream(CtrNonce::assume_unique_for_key(*counter_block));
            let mut offset = 0;
            for width in [1, 7, 19, 43, 5].into_iter().cycle() {
                if offset == streamed.len() {
                    break;
                }
                let end = (offset + width).min(streamed.len());
                cursor.apply_keystream(&mut streamed[offset..end]).unwrap();
                offset = end;
            }
            assert_eq!(streamed, ours_out);
        }};
    }
    match (key, counter_bits.value()) {
        (AesKey::Aes128(bytes), 1) => apply!(Aes128, bytes, 1),
        (AesKey::Aes128(bytes), 8) => apply!(Aes128, bytes, 8),
        (AesKey::Aes128(bytes), 16) => apply!(Aes128, bytes, 16),
        (AesKey::Aes128(bytes), 48) => apply!(Aes128, bytes, 48),
        (AesKey::Aes128(bytes), 32) => apply!(Aes128, bytes, 32),
        (AesKey::Aes128(bytes), 64) => apply!(Aes128, bytes, 64),
        (AesKey::Aes128(bytes), 128) => apply!(Aes128, bytes, 128),
        (AesKey::Aes192(bytes), 1) => apply!(Aes192, bytes, 1),
        (AesKey::Aes192(bytes), 8) => apply!(Aes192, bytes, 8),
        (AesKey::Aes192(bytes), 16) => apply!(Aes192, bytes, 16),
        (AesKey::Aes192(bytes), 48) => apply!(Aes192, bytes, 48),
        (AesKey::Aes192(bytes), 32) => apply!(Aes192, bytes, 32),
        (AesKey::Aes192(bytes), 64) => apply!(Aes192, bytes, 64),
        (AesKey::Aes192(bytes), 128) => apply!(Aes192, bytes, 128),
        (AesKey::Aes256(bytes), 1) => apply!(Aes256, bytes, 1),
        (AesKey::Aes256(bytes), 8) => apply!(Aes256, bytes, 8),
        (AesKey::Aes256(bytes), 16) => apply!(Aes256, bytes, 16),
        (AesKey::Aes256(bytes), 48) => apply!(Aes256, bytes, 48),
        (AesKey::Aes256(bytes), 32) => apply!(Aes256, bytes, 32),
        (AesKey::Aes256(bytes), 64) => apply!(Aes256, bytes, 64),
        (AesKey::Aes256(bytes), 128) => apply!(Aes256, bytes, 128),
        _ => (),
    }
}
