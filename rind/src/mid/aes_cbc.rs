// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::fmt;
use core::marker::PhantomData;

use super::aes::{expand_dec_key, expand_key};
use crate::Error;
use crate::cipher::Algorithm;
use crate::low::{self, AesDecKey, AesKey, Entry, aes_cbc};

/// An AES key for CBC mode, as in WebCrypto's AES-CBC and pyca's
/// `modes.CBC`. The key is wiped on drop.
///
/// CBC is unauthenticated, so anyone who can alter a ciphertext and learn
/// whether it decrypted can decrypt it: Vaudenay's padding oracle needs only
/// that error, however it surfaces. Send a MAC over the IV and ciphertext
/// with each message, as encrypt-then-MAC and RFC 7518's `A128CBC-HS256`
/// do, or use [`crate::aead`] instead.
///
/// Each message needs a fresh [`CbcIv`], normally [`CbcIv::random`]: an IV
/// an attacker can predict, such as a counter, leaks whether a plaintext
/// block equals one they chose.
pub struct AesCbcEncryptingKey<A: Algorithm> {
    key: AesKey,
    _algorithm: PhantomData<A>,
}

impl<A: Algorithm> AesCbcEncryptingKey<A> {
    /// Expands a key whose length is fixed by `A`.
    pub fn new(key: &A::KeyBytes) -> Self {
        let _entry = Entry::new_secret();
        Self {
            key: expand_key(key.as_ref()),
            _algorithm: PhantomData,
        }
    }

    /// Pads `in_out` with PKCS#7, 1 to 16 bytes each holding the count, and
    /// encrypts it in place under `iv`.
    ///
    /// Fails with [`Error::WrongLength`], leaving it padded but unencrypted,
    /// if `in_out` is a buffer whose `extend` does not grow what `as_mut`
    /// returns to whole blocks, as aws-lc-rs's `encrypt` refuses it.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "len % 16 < 16, so pad is 1 to 16"
    )]
    pub fn encrypt<InOut>(&self, iv: CbcIv, in_out: &mut InOut) -> Result<(), Error>
    where
        InOut: AsMut<[u8]> + for<'a> Extend<&'a u8>,
    {
        let pad = 16 - in_out.as_mut().len() % 16;
        in_out.extend(&[pad as u8; 16][..pad]);
        self.encrypt_blocks(iv, in_out.as_mut())
    }

    /// Encrypts `in_out` in place under `iv`, without padding.
    ///
    /// Fails with [`Error::WrongLength`], leaving `in_out` unchanged, if
    /// `in_out` is not a whole number of 16-byte blocks.
    pub fn encrypt_blocks(&self, iv: CbcIv, in_out: &mut [u8]) -> Result<(), Error> {
        let _entry = Entry::new_secret();
        let (blocks, rest) = in_out.as_chunks_mut();
        if !rest.is_empty() {
            return Err(Error::WrongLength);
        }
        self.encrypt_in_place(&iv.0, blocks);
        Ok(())
    }

    fn encrypt_in_place(&self, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
        low::ct::secret_slice(blocks);
        aes_cbc::encrypt(&self.key, iv, blocks);
        low::ct::public_slice(blocks);
    }
}

/// A CBC IV that encrypts one message: random, or one the caller promises an
/// attacker cannot predict.
///
/// It is not `Clone`, so one value encrypts at most one message. Read it with
/// [`CbcIv::as_bytes`] before encrypting to send it alongside the ciphertext.
#[must_use = "a CBC IV must be used for one encryption"]
pub struct CbcIv([u8; 16]);

impl CbcIv {
    /// Draws an IV from the system's secure random source.
    ///
    /// Fails with [`Error::RngFailed`] if the system random source does.
    pub fn random() -> Result<Self, Error> {
        let mut iv = [0; 16];
        crate::rand::fill(&mut iv)?;
        Ok(Self(iv))
    }

    /// Wraps `iv`, which the caller promises an attacker cannot predict:
    /// never a constant, zero, or counter.
    pub fn assume_unpredictable(iv: [u8; 16]) -> Self {
        Self(iv)
    }

    /// The IV's bytes, which the receiver needs to decrypt.
    pub fn as_bytes(&self) -> &[u8; 16] {
        &self.0
    }
}

impl fmt::Debug for CbcIv {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("CbcIv").finish_non_exhaustive()
    }
}

/// An AES key that decrypts in CBC mode; wiped on drop.
///
/// Decryption is unauthenticated: check the MAC over the IV and ciphertext
/// before decrypting, and never let a sender learn that decryption failed,
/// or the error is a padding oracle. See [`AesCbcEncryptingKey`].
pub struct AesCbcDecryptingKey<A: Algorithm> {
    key: AesDecKey,
    _algorithm: PhantomData<A>,
}

impl<A: Algorithm> AesCbcDecryptingKey<A> {
    /// Expands a key whose length is fixed by `A`.
    pub fn new(key: &A::KeyBytes) -> Self {
        let _entry = Entry::new_secret();
        Self {
            key: expand_dec_key(key.as_ref()),
            _algorithm: PhantomData,
        }
    }

    /// Decrypts `in_out` in place under `iv`, checks and removes its PKCS#7
    /// padding, and returns the plaintext at its front.
    ///
    /// Fails with [`Error::DecryptFailed`], leaving `in_out` unchanged, if it
    /// is empty or not a whole number of 16-byte blocks, and clearing it if
    /// its padding is malformed. The padding check runs in constant time.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "blocks was checked nonempty, i < 16 indexes the last block, and `bad` is zero only for pad 1 to 16, at most in_out.len()"
    )]
    pub fn decrypt<'a>(&self, iv: &[u8; 16], in_out: &'a mut [u8]) -> Result<&'a mut [u8], Error> {
        let _entry = Entry::new_secret();
        let (blocks, rest) = in_out.as_chunks_mut();
        if !rest.is_empty() {
            return Err(Error::DecryptFailed);
        }
        if blocks.is_empty() {
            return Err(Error::DecryptFailed);
        }
        aes_cbc::decrypt(&self.key, iv, blocks);

        let last = &blocks[blocks.len() - 1];
        // Hidden once, so no mask below folds into a branch on it.
        let pad = low::ct::opaque(last[15]);
        // Bad if `pad` is 0 or over 16, or any of the last `pad` bytes is not
        // `pad`, computed without a branch on them.
        let mut bad = ct_mask_lt(16, pad) | ct_mask_lt(pad, 1);
        for i in 0..16 {
            bad |= ct_mask_lt(i as u8, pad) & (last[15 - i] ^ pad);
        }

        if low::ct::into_public(low::ct::opaque(bad)) != 0 {
            in_out.fill(0);
            return Err(Error::DecryptFailed);
        }
        // The plaintext, and so its length, is public once it is returned.
        let len = in_out.len() - usize::from(low::ct::into_public(pad));
        low::ct::public_slice(in_out);
        Ok(&mut in_out[..len])
    }

    /// Decrypts `in_out` in place under `iv`, without padding.
    ///
    /// Fails with [`Error::DecryptFailed`], leaving `in_out` unchanged, if
    /// `in_out` is not a whole number of 16-byte blocks.
    pub fn decrypt_blocks(&self, iv: &[u8; 16], in_out: &mut [u8]) -> Result<(), Error> {
        let _entry = Entry::new_secret();
        let (blocks, rest) = in_out.as_chunks_mut();
        if !rest.is_empty() {
            return Err(Error::DecryptFailed);
        }
        aes_cbc::decrypt(&self.key, iv, blocks);
        low::ct::public_slice(blocks);
        Ok(())
    }
}

// Only the backend key occupies storage. Its Drop wipes the entire schedule.
impl<A: Algorithm> core::panic::UnwindSafe for AesCbcEncryptingKey<A> {}
impl<A: Algorithm> core::panic::RefUnwindSafe for AesCbcEncryptingKey<A> {}
impl<A: Algorithm> core::panic::UnwindSafe for AesCbcDecryptingKey<A> {}
impl<A: Algorithm> core::panic::RefUnwindSafe for AesCbcDecryptingKey<A> {}

impl<A: Algorithm> fmt::Debug for AesCbcEncryptingKey<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AesCbcEncryptingKey")
            .field("algorithm", &core::any::type_name::<A>())
            .finish_non_exhaustive()
    }
}

impl<A: Algorithm> fmt::Debug for AesCbcDecryptingKey<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AesCbcDecryptingKey")
            .field("algorithm", &core::any::type_name::<A>())
            .finish_non_exhaustive()
    }
}

/// All ones if `a < b`, else zero, hidden so that no mask becomes a branch.
#[inline]
fn ct_mask_lt(a: u8, b: u8) -> u8 {
    low::ct::opaque((u32::from(a).wrapping_sub(u32::from(b)) >> 8) as u8)
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Window(Vec<u8>, usize);

    impl AsMut<[u8]> for Window {
        fn as_mut(&mut self) -> &mut [u8] {
            &mut self.0[..self.1]
        }
    }

    impl<'a> Extend<&'a u8> for Window {
        fn extend<I: IntoIterator<Item = &'a u8>>(&mut self, iter: I) {
            self.0.extend(iter);
        }
    }
    use crate::cipher::{Aes128, Aes192, Aes256};
    use crate::test::{Acvp, acvp as load_acvp};

    macro_rules! for_aes {
        ($key:expr, |$A:ident, $k:ident| $body:block) => {{
            let $k = $key;
            match $k.len() {
                16 => {
                    type $A = Aes128;
                    $body
                }
                24 => {
                    type $A = Aes192;
                    $body
                }
                32 => {
                    type $A = Aes256;
                    $body
                }
                _ => panic!("unexpected AES key length {}", $k.len()),
            }
        }};
    }

    #[test]
    fn acvp() {
        for group in load_acvp("ACVP-AES-CBC-1.0") {
            let encrypt = match group.str("direction") {
                "encrypt" => true,
                "decrypt" => false,
                other => panic!("unexpected direction {other}"),
            };
            let (input, output) = if encrypt { ("pt", "ct") } else { ("ct", "pt") };
            for test in group.tests() {
                let mut key = test.hex("key");
                let mut iv: [u8; 16] = test.hex("iv").try_into().unwrap();
                match group.str("testType") {
                    "AFT" => for_aes!(key.as_slice(), |A, key| {
                        let mut text = test.hex(input);
                        if encrypt {
                            AesCbcEncryptingKey::<A>::new(key.try_into().unwrap())
                                .encrypt_blocks(CbcIv::assume_unpredictable(iv), &mut text)
                        } else {
                            AesCbcDecryptingKey::<A>::new(key.try_into().unwrap())
                                .decrypt_blocks(&iv, &mut text)
                        }
                        .unwrap();
                        assert_eq!(text, test.hex(output));
                    }),
                    "MCT" => {
                        let mut block: [u8; 16] = test.hex(input).try_into().unwrap();
                        for result in test["resultsArray"].as_array().unwrap() {
                            assert_eq!(key, result.hex("key"));
                            assert_eq!(iv, &result.hex("iv")[..]);
                            assert_eq!(block, &result.hex(input)[..]);
                            let mut chain = iv;
                            let mut outputs = [iv; 2];
                            for_aes!(key.as_slice(), |A, key| {
                                let enc = AesCbcEncryptingKey::<A>::new(key.try_into().unwrap());
                                let dec = AesCbcDecryptingKey::<A>::new(key.try_into().unwrap());
                                for _ in 0..1000 {
                                    let mut out = block;
                                    if encrypt {
                                        enc.encrypt_blocks(
                                            CbcIv::assume_unpredictable(chain),
                                            &mut out,
                                        )
                                    } else {
                                        dec.decrypt_blocks(&chain, &mut out)
                                    }
                                    .unwrap();
                                    chain = if encrypt { out } else { block };
                                    block = outputs[1];
                                    outputs = [outputs[1], out];
                                }
                            });
                            assert_eq!(outputs[1], &result.hex(output)[..]);
                            crate::test::aes_mct_next_key(&mut key, &outputs[0], &outputs[1]);
                            iv = outputs[1];
                            block = outputs[0];
                        }
                    }
                    other => panic!("unexpected test type {other}"),
                }
            }
        }
    }

    // Every length round trips, padded to the next whole block, and only a
    // whole number of blocks is accepted unpadded. The lengths cross the
    // backends' 2- and 8-block loops.
    #[test]
    fn lengths() {
        let enc = AesCbcEncryptingKey::<Aes256>::new(&[0x42; 32]);
        let dec = AesCbcDecryptingKey::<Aes256>::new(&[0x42; 32]);
        let iv = [0x24; 16];
        for len in 0..=150usize {
            let msg: Vec<u8> = (0..len as u8).collect();
            let mut buf = msg.clone();
            enc.encrypt(CbcIv::assume_unpredictable(iv), &mut buf)
                .unwrap();
            assert_eq!(buf.len(), (len / 16 + 1) * 16, "{len}");
            assert_eq!(dec.decrypt(&iv, &mut buf).unwrap(), msg, "{len}");

            let mut buf = msg.clone();
            let result = enc.encrypt_blocks(CbcIv::assume_unpredictable(iv), &mut buf);
            let whole = len.is_multiple_of(16);
            assert_eq!(result.is_ok(), whole, "{len}");
            if !whole {
                assert_eq!(buf, msg, "refused encrypt wrote");
            }
            let result = dec.decrypt_blocks(&iv, &mut buf);
            assert_eq!(result.is_ok(), whole, "{len}");
            assert_eq!(buf, msg, "{len}");

            // padded decryption refuses what no encryption makes, untouched
            if len == 0 || !whole {
                let mut buf = msg.clone();
                assert_eq!(dec.decrypt(&iv, &mut buf), Err(Error::DecryptFailed));
                assert_eq!(buf, msg, "refused decrypt wrote");
            }
        }
    }

    // A buffer whose window padding cannot grow to whole blocks is refused,
    // as aws-lc-rs refuses it, rather than encrypted in part, and its
    // plaintext stays as it was.
    #[test]
    fn refuses_a_buffer_padding_cannot_grow() {
        let enc = AesCbcEncryptingKey::<Aes128>::new(&[0x42; 16]);
        for window in [1, 17] {
            let msg: Vec<u8> = (0..window as u8).collect();
            let mut buf = Window(msg.clone(), window);
            assert_eq!(
                enc.encrypt(CbcIv::assume_unpredictable([0x24; 16]), &mut buf),
                Err(Error::WrongLength),
                "{window}"
            );
            assert_eq!(buf.0[..window], msg, "{window}");
        }
    }

    // Each way PKCS#7 padding can be malformed fails alike and clears the
    // buffer, and each well-formed padding length is removed.
    #[test]
    fn padding() {
        let enc = AesCbcEncryptingKey::<Aes128>::new(&[0x42; 16]);
        let dec = AesCbcDecryptingKey::<Aes128>::new(&[0x42; 16]);
        let iv = [0x24; 16];
        let check = |padded: &[u8]| {
            let mut buf = padded.to_vec();
            enc.encrypt_blocks(CbcIv::assume_unpredictable(iv), &mut buf)
                .unwrap();
            let result = dec.decrypt(&iv, &mut buf).map(|pt| pt.len());
            if result.is_err() {
                assert!(buf.iter().all(|b| *b == 0));
            }
            result
        };
        for pad in 1..=16u8 {
            let mut block = [0xaa; 32];
            block[32 - usize::from(pad)..].fill(pad);
            assert_eq!(check(&block), Ok(32 - usize::from(pad)), "pad {pad}");
            for i in 1..pad {
                let mut bad = block;
                bad[31 - usize::from(i)] ^= 1;
                assert_eq!(check(&bad), Err(Error::DecryptFailed), "pad {pad} byte {i}");
            }
        }
        let mut block = [0x10; 32];
        for last in [0, 17, 0x20, 0x80, 0xff] {
            block[31] = last;
            assert_eq!(check(&block), Err(Error::DecryptFailed));
        }
    }

    #[test]
    fn round_trip() {
        let enc = AesCbcEncryptingKey::<Aes128>::new(&[0; 16]);
        let dec = AesCbcDecryptingKey::<Aes128>::new(&[0; 16]);
        let iv = [7; 16];
        let mut text = b"hello".to_vec();
        enc.encrypt(CbcIv::assume_unpredictable(iv), &mut text)
            .unwrap();
        assert_eq!(dec.decrypt(&iv, &mut text).unwrap(), b"hello");
    }

    #[cfg(rind_backend = "arm")]
    #[test]
    #[ignore = "admin/ct-qemu runs it under qemu-arm"]
    fn ct_qemu_aes_cbc() {
        use crate::low::ct_qemu;

        let seed = ct_qemu::seed().to_le_bytes();
        let bytes = |n| seed.iter().cycle().take(n).copied().collect::<Vec<u8>>();
        macro_rules! run {
            ($A:ty, $len:expr) => {{
                let key = bytes($len);
                let enc = ct_qemu::traced(|| {
                    AesCbcEncryptingKey::<$A>::new(key.as_slice().try_into().unwrap())
                });
                let dec = ct_qemu::traced(|| {
                    AesCbcDecryptingKey::<$A>::new(key.as_slice().try_into().unwrap())
                });
                assert!(matches!(enc.key, AesKey::Hw(_)), "the crypto extension");
                let iv = bytes(16).try_into().unwrap();
                let mut msg = bytes(6 * 16 + 5);
                ct_qemu::traced(|| enc.encrypt(CbcIv::assume_unpredictable(iv), &mut msg)).unwrap();
                ct_qemu::traced(|| dec.decrypt(&iv, &mut msg)).unwrap();
            }};
        }
        run!(Aes128, 16);
        run!(Aes192, 24);
        run!(Aes256, 32);
    }
}
