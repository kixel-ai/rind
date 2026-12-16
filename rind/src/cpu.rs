// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! CPU support.

use core::marker::PhantomData;

use crate::low;

/// Reports whether rind runs AES on CPU instructions, as aws-lc's `EVP_has_aes_hardware` does.
///
/// Where it doesn't, ChaCha20-Poly1305 is faster than AES-GCM, so a protocol
/// that negotiates between them should prefer it.
#[must_use]
#[inline]
pub fn has_aes_hardware() -> bool {
    low::cpu::has_aes_hardware()
}

/// Holds data-independent timing (DIT) on for this thread until dropped.
///
/// On an aarch64 CPU with DIT, every rind call that handles a secret runs
/// with it, turning it on at entry and back off on return. On Apple's M1
/// that costs about 55 ns a call, a fifth of sealing a 1350-byte QUIC
/// packet, so holding a guard across a batch of calls pays it once instead,
/// for calls made directly or through an adapter such as rind-rustls.
/// Everywhere else, and on a target without an OS, where each call still
/// sets DIT itself, the guard does nothing.
///
/// Everything the thread runs while a guard is held runs with DIT, rind's
/// code or not. DIT stays on until the thread's last guard drops, in
/// whatever order they drop, and then turns off only if the first guard
/// found it off.
///
/// ```
/// use rind::aead::{AES_128_GCM, Key, Nonce};
///
/// let key = Key::new(&AES_128_GCM, &[0x42; 16]).unwrap();
/// let mut packets = [[0u8; 1200]; 4];
///
/// let _dit = rind::cpu::Dit::hold();
/// for (number, packet) in packets.iter_mut().enumerate() {
///     let mut nonce = [0u8; 12];
///     nonce[4..].copy_from_slice(&(number as u64).to_be_bytes());
///     let nonce = Nonce::assume_unique_for_key(nonce);
///     key.seal_in_place_separate_tag(nonce, b"header", packet)
///         .unwrap();
/// }
/// ```
///
/// DIT belongs to a thread, so the guard can't leave the one that made it,
/// nor live across an `.await` in a task a multi-threaded runtime may move:
///
/// ```compile_fail,E0277
/// let dit = rind::cpu::Dit::hold();
/// std::thread::spawn(move || drop(dit));
/// ```
#[must_use = "DIT turns back off when the guard drops"]
#[derive(Debug)]
pub struct Dit {
    // Neither `Send` nor `Sync`: dropping it on another thread would count
    // against that thread's guards.
    _thread: PhantomData<*const ()>,
}

impl Dit {
    /// Turns DIT on for this thread, if rind sets it here, until the guard drops.
    #[inline]
    pub fn hold() -> Self {
        low::cpu::dit_hold();
        Self {
            _thread: PhantomData,
        }
    }
}

impl Drop for Dit {
    #[inline]
    fn drop(&mut self) {
        low::cpu::dit_release();
    }
}

#[cfg(test)]
mod test;
