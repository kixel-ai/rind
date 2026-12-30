// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::fmt;
use core::marker::PhantomData;
use core::mem::ManuallyDrop;

use crate::Error;
use crate::cipher::Algorithm;
use crate::low::{
    self, AesDecKey, AesKey, Entry, ct_equal, ct_equal_word, zeroable, zeroise_value,
};

/// RFC 3394's default initial value, which unwrapping checks.
const IV: [u8; 8] = [0xa6; 8];

/// RFC 5649's alternative initial value, which the key's length follows.
const AIV: [u8; 4] = [0xa6, 0x59, 0x59, 0xa6];

/// RFC 3394 AES key wrap.
#[derive(Debug)]
pub enum Kw {}

/// RFC 5649 AES key wrap with padding.
#[derive(Debug)]
pub enum Kwp {}

/// A key-wrap mode marker.
pub trait Mode: sealed::Sealed + Sized + Send + Sync + Unpin + 'static {}
mod sealed {
    pub trait Sealed {}
}
impl sealed::Sealed for Kw {}
impl sealed::Sealed for Kwp {}
impl Mode for Kw {}
impl Mode for Kwp {}

/// An AES key-encryption key whose AES size and wrapping mode are fixed by
/// types; wiped on drop.
///
/// Wrapping is deterministic and authenticated: a wrapped key that was
/// altered fails to unwrap.
///
/// Each call expands the schedule it needs, as aws-lc does: a KEK usually
/// wraps or unwraps once, as pyca's functions and JWE use it, and holding
/// both schedules would cost that call a second expansion.
pub struct AesKek<A: Algorithm, M: Mode = Kw> {
    key: [u8; 32],
    _algorithm: PhantomData<A>,
    _mode: PhantomData<M>,
}

impl<A: Algorithm, M: Mode> AesKek<A, M> {
    /// Expands an AES key-encryption key.
    #[expect(
        clippy::indexing_slicing,
        reason = "the sealed AES marker fixes KEY_LEN to 16, 24, or 32 and KeyBytes has that exact length"
    )]
    pub fn new(key: &A::KeyBytes) -> Self {
        let _entry = Entry::new_secret();
        // Mark a copy: the caller's buffer may be shared, or a promoted constant.
        let mut copy = [0u8; 32];
        copy[..A::KEY_LEN].copy_from_slice(key.as_ref());
        low::ct::secret_slice(&mut copy[..A::KEY_LEN]);
        Self {
            key: copy,
            _algorithm: PhantomData,
            _mode: PhantomData,
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "the sealed AES marker fixes KEY_LEN to 16, 24, or 32"
    )]
    fn key(&self) -> &[u8] {
        &self.key[..A::KEY_LEN]
    }

    fn wrap_kw(&self, key: &[u8], wrapped: &mut [u8]) -> Result<(), Error> {
        self.wrap(key, wrapped)
    }
    fn unwrap_kw<'a>(&self, wrapped: &[u8], key: &'a mut [u8]) -> Result<&'a mut [u8], Error> {
        match self.unwrap(wrapped, key) {
            Ok(()) => Ok(key),
            Err(error) => Err(error),
        }
    }
}

impl<A: Algorithm> AesKek<A, Kw> {
    /// Wraps `key` with RFC 3394 AES-KW.
    ///
    /// `key` must be at least 16 bytes and a multiple of 8 bytes. `wrapped`
    /// must be exactly 8 bytes longer. A length error leaves `wrapped` alone.
    pub fn wrap_key(&self, key: &[u8], wrapped: &mut [u8]) -> Result<(), Error> {
        self.wrap_kw(key, wrapped)
    }
    /// Unwraps RFC 3394 AES-KW into `key`.
    ///
    /// `wrapped` must be at least 24 bytes and a multiple of 8 bytes, and
    /// `key` must be exactly 8 bytes shorter. Authentication failure clears
    /// `key` before returning [`Error::DecryptFailed`].
    pub fn unwrap_key<'a>(&self, wrapped: &[u8], key: &'a mut [u8]) -> Result<&'a mut [u8], Error> {
        self.unwrap_kw(wrapped, key)
    }
}

impl<A: Algorithm> AesKek<A, Kwp> {
    /// Wraps `key` with RFC 5649 AES-KWP.
    ///
    /// `wrapped` must be `key.len().next_multiple_of(8) + 8` bytes. An empty
    /// key or a length error leaves `wrapped` alone.
    pub fn wrap_key(&self, key: &[u8], wrapped: &mut [u8]) -> Result<(), Error> {
        self.wrap_padded(key, wrapped)
    }
    /// Unwraps RFC 5649 AES-KWP into `key`.
    ///
    /// `wrapped` must be at least 16 bytes and a multiple of 8 bytes, and
    /// `key` must be exactly 8 bytes shorter. Authentication or padding
    /// failure clears `key` before returning [`Error::DecryptFailed`].
    pub fn unwrap_key<'a>(&self, wrapped: &[u8], key: &'a mut [u8]) -> Result<&'a mut [u8], Error> {
        self.unwrap_padded(wrapped, key)
    }
}

impl<A: Algorithm, M: Mode> AesKek<A, M> {
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "the length is bounded by a slice"
    )]
    fn wrap(&self, key: &[u8], wrapped: &mut [u8]) -> Result<(), Error> {
        let _entry = Entry::new_secret();
        if key.len() < 16 || !key.len().is_multiple_of(8) || wrapped.len() != key.len() + 8 {
            return Err(Error::WrongLength);
        }
        let (a, r) = wrapped.split_at_mut(8);
        r.copy_from_slice(key);
        low::ct::secret_slice(r);

        // Expanded for this call, so it skips its wipe.
        let aes = ManuallyDrop::new(AesKey::new(self.key()));
        a.copy_from_slice(&wrap_blocks(&aes, IV, r.as_chunks_mut().0));
        low::ct::public_slice(wrapped);
        Ok(())
    }

    #[expect(
        clippy::arithmetic_side_effects,
        clippy::unwrap_used,
        reason = "lengths are checked before subtraction and fixed-size block conversions"
    )]
    fn unwrap(&self, wrapped: &[u8], key: &mut [u8]) -> Result<(), Error> {
        let _entry = Entry::new_secret();
        if wrapped.len() < 24 || !wrapped.len().is_multiple_of(8) {
            return Err(Error::DecryptFailed);
        }
        if key.len() != wrapped.len() - 8 {
            return Err(Error::WrongLength);
        }
        let (a, c) = wrapped.split_at(8);
        key.copy_from_slice(c);

        // Expanded for this call, so it skips its wipe.
        let aes = ManuallyDrop::new(AesDecKey::new(self.key()));
        let a = unwrap_blocks(&aes, a.try_into().unwrap(), key.as_chunks_mut().0);
        if low::ct::into_public(ct_equal(&a, &IV)) {
            low::ct::public_slice(key);
            Ok(())
        } else {
            // avoid unauthenticated key leak
            key.fill(0);
            Err(Error::DecryptFailed)
        }
    }

    #[expect(
        clippy::arithmetic_side_effects,
        reason = "rounding a slice length fits in usize"
    )]
    fn wrap_padded(&self, key: &[u8], wrapped: &mut [u8]) -> Result<(), Error> {
        let _entry = Entry::new_secret();
        let Ok(len) = u32::try_from(key.len()) else {
            return Err(Error::WrongLength);
        };
        if key.is_empty() || wrapped.len() != key.len().next_multiple_of(8) + 8 {
            return Err(Error::WrongLength);
        }
        let mut aiv = [0u8; 8];
        aiv[..4].copy_from_slice(&AIV);
        aiv[4..].copy_from_slice(&len.to_be_bytes());
        let (a, r) = wrapped.split_at_mut(8);
        let (r_key, r_pad) = r.split_at_mut(key.len());
        r_key.copy_from_slice(key);
        r_pad.fill(0);
        low::ct::secret_slice(r);

        // Expanded for this call, so it skips its wipe.
        let aes = ManuallyDrop::new(AesKey::new(self.key()));
        if r.len() == 8 {
            // A single padded block is encrypted on its own, not wrapped.
            let mut block = [0u8; 16];
            block[..8].copy_from_slice(&aiv);
            block[8..].copy_from_slice(r);
            wrapped.copy_from_slice(&aes.encrypt_block(&block));
        } else {
            a.copy_from_slice(&wrap_blocks(&aes, aiv, r.as_chunks_mut().0));
        }
        low::ct::public_slice(wrapped);
        Ok(())
    }

    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        clippy::unwrap_used,
        reason = "wrapped.len() >= 16 and a multiple of 8 and key.len() = wrapped.len() - 8 were checked, so each fixed-size conversion fits, i < key.len(), and `bad` is zero only for claimed <= key.len()"
    )]
    fn unwrap_padded<'a>(&self, wrapped: &[u8], key: &'a mut [u8]) -> Result<&'a mut [u8], Error> {
        let _entry = Entry::new_secret();
        if wrapped.len() < 16 || !wrapped.len().is_multiple_of(8) {
            return Err(Error::DecryptFailed);
        }
        if key.len() != wrapped.len() - 8 {
            return Err(Error::WrongLength);
        }

        // Expanded for this call, so it skips its wipe.
        let aes = ManuallyDrop::new(AesDecKey::new(self.key()));
        let aiv = if key.len() == 8 {
            let mut block: [u8; 16] = wrapped.try_into().unwrap();
            aes.decrypt_block(&mut block);
            key.copy_from_slice(&block[8..]);
            block[..8].try_into().unwrap()
        } else {
            let (a, c) = wrapped.split_at(8);
            key.copy_from_slice(c);
            unwrap_blocks(&aes, a.try_into().unwrap(), key.as_chunks_mut().0)
        };

        // Valid if the AIV's constant matches, the claimed length ends in the
        // last block, and every byte after it is zero, checked without
        // branching on any. Each folds into the one word revealed, since the
        // compiler splits `a & b` of two bools into a branch on each.
        // `claimed` is hidden, or the compiler, knowing it fits 32 bits, reads
        // each `past` below as a comparison and branches on it where the CPU
        // has no conditional move.
        let claimed = low::ct::opaque(u64::from(u32::from_be_bytes(aiv[4..].try_into().unwrap())));
        let mut bad = low::ct::opaque((key.len() as u64).wrapping_sub(claimed) >> 3);
        #[expect(
            clippy::needless_range_loop,
            reason = "indexed rather than iterating `enumerate().skip()`, which Aeneas cannot translate, so `proofs/` can prove it"
        )]
        for i in key.len() - 8..key.len() {
            // all ones if `i` is at or past the claimed length
            let past = low::ct::opaque(((i as u64).wrapping_sub(claimed) >> 63).wrapping_sub(1));
            bad |= low::ct::opaque(past & u64::from(key[i]));
        }
        // The AIV's verdict stays secret until `bad` is revealed, so no
        // check above becomes a branch of its own.
        bad |= ct_equal_word(&aiv[..4], &AIV) ^ 1;
        if low::ct::into_public(low::ct::opaque(bad)) == 0 {
            low::ct::public_slice(key);
            Ok(&mut key[..low::ct::into_public(claimed) as usize])
        } else {
            // avoid unauthenticated key leak
            key.fill(0);
            Err(Error::DecryptFailed)
        }
    }
}

impl<A: Algorithm, M: Mode> fmt::Debug for AesKek<A, M> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AesKek").finish_non_exhaustive()
    }
}
impl<A: Algorithm, M: Mode> core::panic::UnwindSafe for AesKek<A, M> {}
impl<A: Algorithm, M: Mode> core::panic::RefUnwindSafe for AesKek<A, M> {}
impl<A: Algorithm, M: Mode> Drop for AesKek<A, M> {
    fn drop(&mut self) {
        zeroise_value(self);
    }
}
zeroable!(unsafe impl<A: Algorithm, M: Mode> Zeroable for AesKek<A, M>);

/// RFC 3394's wrapping of `r` in place under the initial value `a`,
/// returning the integrity value.
///
/// A is passed by value and each block is built afresh: copying it through
/// one buffer the cipher returns into put store-to-load round trips on the
/// serial chain, a few nanoseconds a block.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "r is under 2^61 blocks, so j * n < 6 * 2^61 fits in u64"
)]
fn wrap_blocks(aes: &AesKey, mut a: [u8; 8], r: &mut [[u8; 8]]) -> [u8; 8] {
    let n = r.len() as u64;
    for j in 0..6 {
        a = wrap_pass(aes, a, j * n, r);
    }
    a
}

/// One of wrapping's six passes over `r`, its steps counting from `t + 1`.
///
/// A function of its own, indexing `r`, since Aeneas translates neither a
/// loop nested in another that writes through a reference nor one over
/// `iter_mut`, so `proofs/` can prove it.
#[inline(always)]
#[expect(
    clippy::needless_range_loop,
    reason = "indexed, since Aeneas cannot translate a loop over `iter_mut`"
)]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    clippy::unwrap_used,
    reason = "i < r.len(), t stays at most 6 * r.len() < 2^64, and a 16-byte block has 8-byte first and last chunks"
)]
fn wrap_pass(aes: &AesKey, mut a: [u8; 8], mut t: u64, r: &mut [[u8; 8]]) -> [u8; 8] {
    for i in 0..r.len() {
        t += 1;
        let out = aes.encrypt_block(&block(&a, &r[i]));
        a = xor_step(out[..8].try_into().unwrap(), t);
        r[i] = out[8..].try_into().unwrap();
    }
    a
}

/// RFC 3394's unwrapping of `r` in place from the integrity value `a`,
/// returning the initial value for the caller to check.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "j < 6 and r is under 2^61 blocks, so (6 - j) * n fits in u64"
)]
fn unwrap_blocks(aes: &AesDecKey, mut a: [u8; 8], r: &mut [[u8; 8]]) -> [u8; 8] {
    let n = r.len() as u64;
    for j in 0..6 {
        a = unwrap_pass(aes, a, (6 - j) * n, r);
    }
    a
}

/// One of unwrapping's six passes over `r`, from its last block, its steps
/// counting down from `t`, as [`wrap_pass`] is shaped for Aeneas.
#[inline(always)]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    clippy::unwrap_used,
    reason = "j < r.len(), so i = r.len() - 1 - j is a block index, t starts at (6 - j) * r.len() and falls by one per block, and a 16-byte block has 8-byte first and last chunks"
)]
fn unwrap_pass(aes: &AesDecKey, mut a: [u8; 8], mut t: u64, r: &mut [[u8; 8]]) -> [u8; 8] {
    for j in 0..r.len() {
        let i = r.len() - 1 - j;
        let mut b = block(&xor_step(&a, t), &r[i]);
        t -= 1;
        aes.decrypt_block(&mut b);
        a = b[..8].try_into().unwrap();
        r[i] = b[8..].try_into().unwrap();
    }
    a
}

/// A XORed with step `t`, big-endian.
///
/// Explicitly big-endian, so one proof holds whichever byte order the target
/// has. The compiler cancels A's two swaps, leaving only the step's.
#[inline]
fn xor_step(a: &[u8; 8], t: u64) -> [u8; 8] {
    (u64::from_be_bytes(*a) ^ t).to_be_bytes()
}

/// A followed by R[i].
#[inline]
fn block(a: &[u8; 8], r_i: &[u8; 8]) -> [u8; 16] {
    let mut block = [0u8; 16];
    block[..8].copy_from_slice(a);
    block[8..].copy_from_slice(r_i);
    block
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cipher::{Aes128, Aes192, Aes256};
    use crate::test::{Acvp, acvp};

    macro_rules! for_kek {
        ($key:expr, $mode:ty, |$A:ident, $k:ident| $body:block) => {{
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

    fn acvp_set(name: &str, mode_kwp: bool) {
        macro_rules! run {
            ($mode:ty) => {
                for group in acvp(name) {
                    assert_eq!(group.str("kwCipher"), "cipher");
                    let encrypt = match group.str("direction") {
                        "encrypt" => true,
                        "decrypt" => false,
                        other => panic!("unexpected direction {other}"),
                    };
                    for test in group.tests() {
                        let key = test.hex("key");
                        let ct = test.hex("ct");
                        for_kek!(key.as_slice(), $mode, |A, key| {
                            let kek = AesKek::<A, $mode>::new(key.try_into().unwrap());
                            if encrypt {
                                let mut wrapped = vec![0; ct.len()];
                                kek.wrap_key(&test.hex("pt"), &mut wrapped).unwrap();
                                assert_eq!(wrapped, ct);
                            } else {
                                let mut unwrapped = vec![0; ct.len().saturating_sub(8)];
                                let result =
                                    kek.unwrap_key(&ct, &mut unwrapped).map(|key| key.to_vec());
                                if test.flag("testPassed") {
                                    assert_eq!(result.unwrap(), test.hex("pt"));
                                } else {
                                    assert_eq!(result, Err(Error::DecryptFailed));
                                }
                            }
                        });
                    }
                }
            };
        }
        if mode_kwp {
            run!(Kwp);
        } else {
            run!(Kw);
        }
    }

    #[test]
    fn acvp_kw() {
        acvp_set("ACVP-AES-KW-1.0", false);
    }

    #[test]
    fn acvp_kwp() {
        acvp_set("ACVP-AES-KWP-1.0", true);
    }

    #[test]
    fn padded() {
        let kek = AesKek::<Aes128, Kwp>::new(&[0x42; 16]);
        let enc = AesKey::new(&[0x42; 16]);
        let _entry = Entry::new_secret();
        for len in 1..=24usize {
            let key: Vec<u8> = (1..=len as u8).collect();
            let mut wrapped = vec![0u8; len.next_multiple_of(8) + 8];
            kek.wrap_key(&key, &mut wrapped).unwrap();
            let mut out = vec![0xaa; wrapped.len() - 8];
            assert_eq!(kek.unwrap_key(&wrapped, &mut out).unwrap(), key);

            for i in [0, 3, 4, 7, 8, wrapped.len() - 1] {
                let mut tampered = wrapped.clone();
                tampered[i] ^= 1;
                let mut out = vec![0xaa; wrapped.len() - 8];
                assert_eq!(
                    kek.unwrap_key(&tampered, &mut out),
                    Err(Error::DecryptFailed)
                );
                assert!(out.iter().all(|b| *b == 0));
            }

            let padded = len.next_multiple_of(8);
            for claimed in [0, len - 1, len + 1, padded, padded + 1, padded - 8] {
                for pad_byte in [0u8, 1] {
                    let mut plain = key.clone();
                    plain.resize(padded, pad_byte);
                    let mut aiv = [0u8; 8];
                    aiv[..4].copy_from_slice(&AIV);
                    aiv[4..].copy_from_slice(&(claimed as u32).to_be_bytes());
                    let mut forged = vec![0u8; padded + 8];
                    if padded == 8 {
                        let mut block = [0u8; 16];
                        block[..8].copy_from_slice(&aiv);
                        block[8..].copy_from_slice(&plain);
                        forged.copy_from_slice(&enc.encrypt_block(&block));
                    } else {
                        forged[8..].copy_from_slice(&plain);
                        let a = wrap_blocks(&enc, aiv, forged[8..].as_chunks_mut().0);
                        forged[..8].copy_from_slice(&a);
                    }
                    let valid = claimed > padded - 8
                        && claimed <= padded
                        && plain[claimed..].iter().all(|b| *b == 0);
                    let mut out = vec![0xaa; padded];
                    let result = kek.unwrap_key(&forged, &mut out);
                    assert_eq!(
                        result.is_ok(),
                        valid,
                        "len {len} claimed {claimed} pad {pad_byte}"
                    );
                    if !valid {
                        assert!(out.iter().all(|b| *b == 0));
                    }
                }
            }
        }
    }

    #[test]
    fn unwrap_failure_clears_key() {
        let kek = AesKek::<Aes128, Kw>::new(&[0x42; 16]);
        let mut wrapped = [0u8; 40];
        kek.wrap_key(&[0x24; 32], &mut wrapped).unwrap();
        for i in [0, 7, 8, 39] {
            let mut tampered = wrapped;
            tampered[i] ^= 1;
            let mut key = [0xaa; 32];
            assert_eq!(
                kek.unwrap_key(&tampered, &mut key),
                Err(Error::DecryptFailed)
            );
            assert_eq!(key, [0; 32]);
        }
    }

    #[test]
    fn lengths() {
        let kw = AesKek::<Aes256, Kw>::new(&[0x42; 32]);
        let kwp = AesKek::<Aes256, Kwp>::new(&[0x42; 32]);
        let buf = [0x55u8; 64];
        for len in 0..=48usize {
            let mut wrapped = vec![0xaa; len + 8];
            let valid = len >= 16 && len.is_multiple_of(8);
            assert_eq!(kw.wrap_key(&buf[..len], &mut wrapped).is_ok(), valid);
            if !valid {
                assert!(wrapped.iter().all(|b| *b == 0xaa));
            }

            let mut key = vec![0xaa; len.saturating_sub(8)];
            let result = kw.unwrap_key(&buf[..len], &mut key);
            assert_eq!(result, Err(Error::DecryptFailed), "unwrap {len}");
            if len < 24 || !len.is_multiple_of(8) {
                assert!(key.iter().all(|b| *b == 0xaa), "refused unwrap wrote");
            }

            let mut wrapped = [0u8; 32];
            assert_eq!(
                kw.wrap_key(&buf[..16], &mut wrapped),
                Err(Error::WrongLength)
            );
            kw.wrap_key(&buf[..24], &mut wrapped).unwrap();
            let mut key = [0u8; 16];
            assert_eq!(kw.unwrap_key(&wrapped, &mut key), Err(Error::WrongLength));

            let wanted = len.next_multiple_of(8) + 8;
            for out_len in [wanted - 1, wanted, wanted + 1, wanted + 8] {
                let mut wrapped = vec![0xaa; out_len];
                let result = kwp.wrap_key(&buf[..len], &mut wrapped);
                let valid = len > 0 && out_len == wanted;
                assert_eq!(result.is_ok(), valid, "wrap_padded {len} into {out_len}");
                if !valid {
                    assert!(wrapped.iter().all(|b| *b == 0xaa));
                }
            }

            let mut key = vec![0xaa; len.saturating_sub(8)];
            let result = kwp.unwrap_key(&buf[..len], &mut key);
            assert_eq!(result, Err(Error::DecryptFailed), "unwrap_padded {len}");
            if len < 16 || !len.is_multiple_of(8) {
                assert!(
                    key.iter().all(|b| *b == 0xaa),
                    "refused unwrap_padded wrote"
                );
            }
        }

        let mut wrapped = [0u8; 16];
        kwp.wrap_key(&buf[..1], &mut wrapped).unwrap();
        for key_len in [7, 9, 16] {
            let mut key = vec![0u8; key_len];
            assert_eq!(kwp.unwrap_key(&wrapped, &mut key), Err(Error::WrongLength));
        }
    }

    #[test]
    fn round_trip_kw() {
        let kek = AesKek::<Aes128, Kw>::new(&[0; 16]);
        let mut wrapped = [0; 24];
        kek.wrap_key(&[1; 16], &mut wrapped).unwrap();
        let mut out = [0; 16];
        assert_eq!(kek.unwrap_key(&wrapped, &mut out).unwrap(), &[1; 16]);
    }

    #[test]
    fn round_trip_kwp() {
        let kek = AesKek::<Aes128, Kwp>::new(&[0; 16]);
        let mut wrapped = [0; 24];
        kek.wrap_key(&[1; 16], &mut wrapped).unwrap();
        let mut out = [0; 16];
        assert_eq!(kek.unwrap_key(&wrapped, &mut out).unwrap(), &[1; 16]);
    }

    #[cfg(rind_backend = "arm")]
    #[test]
    #[ignore = "admin/ct-qemu runs it under qemu-arm"]
    fn ct_qemu_aes_kw() {
        use crate::low::ct_qemu;

        let seed = ct_qemu::seed().to_le_bytes();
        let bytes = |n| seed.iter().cycle().take(n).copied().collect::<Vec<u8>>();
        macro_rules! run {
            ($A:ty, $len:expr) => {{
                let kek_bytes = bytes($len);
                let kek = ct_qemu::traced(|| {
                    AesKek::<$A, Kw>::new(kek_bytes.as_slice().try_into().unwrap())
                });
                assert!(
                    matches!(AesDecKey::new(kek.key()), AesDecKey::Hw(_)),
                    "the crypto extension"
                );
                let key = bytes(32);
                let mut wrapped = [0u8; 40];
                ct_qemu::traced(|| kek.wrap_key(&key, &mut wrapped)).unwrap();
                let mut unwrapped = [0u8; 32];
                ct_qemu::traced(|| kek.unwrap_key(&wrapped, &mut unwrapped)).unwrap();
                let kekp = AesKek::<$A, Kwp>::new(kek_bytes.as_slice().try_into().unwrap());
                for len in [5usize, 31] {
                    let mut wrapped = [0u8; 40];
                    let wrapped = &mut wrapped[..len.next_multiple_of(8) + 8];
                    ct_qemu::traced(|| kekp.wrap_key(&key[..len], wrapped)).unwrap();
                    let mut unwrapped = [0u8; 32];
                    let unwrapped = &mut unwrapped[..wrapped.len() - 8];
                    ct_qemu::traced(|| kekp.unwrap_key(wrapped, unwrapped).map(|k| k.len()))
                        .unwrap();
                }
            }};
        }
        run!(Aes128, 16);
        run!(Aes192, 24);
        run!(Aes256, 32);
    }
}
