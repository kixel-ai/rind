//! What the bench targets share: the inputs their rows take, and the DIT
//! guard rind's rows hold.
//!
//! A benchmark's name is its file, then its modules, its function, and its
//! argument, as swole names it: `rind-bench/benches/sha2.rs::sha256::rind[32B]`.
//! `admin/bench-report` and the weekly bench read each as an ID, the path after
//! the file with `/` for `::` and `-` for `_`, then the argument:
//! `sha256/rind/32B`. So a module is an operation, or a part of one, and a
//! function a library, unless a row's ID puts it elsewhere.

use std::fmt;
use std::ops::{Deref, DerefMut};

/// Match Graviola’s per-call clock for ML-KEM-768 decapsulation without regenerating borrowed keys.
pub fn per_call<T>(_: &T) {}

/// A message length, shown as its rows show it, such as `1350B`.
#[derive(Clone, Copy, Debug)]
pub struct Size {
    pub len: usize,
    name: &'static str,
}

impl Size {
    pub const fn new(len: usize, name: &'static str) -> Self {
        Self { len, name }
    }

    /// A zeroed buffer of this length.
    pub fn zeros(self) -> Buf {
        Buf::zeros(self.len)
    }
}

/// A zeroed buffer starting on a 64-byte boundary, so a row's time doesn't
/// depend on where the allocator put it. Past 16 bytes, `vec!`'s alignment
/// follows the process's earlier allocations, which can differ between
/// `swole bench <base>`'s two sides, and the VAES AES-GCM kernels take 2 to 4%
/// longer at 16 KB on Arrow Lake over a buffer 16 bytes past a 32-byte
/// boundary.
pub struct Buf {
    bytes: Vec<u8>,
    start: usize,
    len: usize,
}

impl Buf {
    /// `len` zeros.
    pub fn zeros(len: usize) -> Self {
        let bytes = vec![0; len + 63];
        let start = bytes.as_ptr().addr().wrapping_neg() % 64;
        Self { bytes, start, len }
    }
}

impl PartialEq for Buf {
    fn eq(&self, other: &Self) -> bool {
        **self == **other
    }
}

impl fmt::Debug for Buf {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        (**self).fmt(f)
    }
}

impl Deref for Buf {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        &self.bytes[self.start..][..self.len]
    }
}

impl DerefMut for Buf {
    fn deref_mut(&mut self) -> &mut [u8] {
        &mut self.bytes[self.start..][..self.len]
    }
}

impl fmt::Display for Size {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name)
    }
}

/// Message sizes for ciphers and AEADs: a short token, QUIC datagrams at and
/// near the common 1200- and 1350-byte MTUs, and a full TLS record.
pub const SIZES: [Size; 4] = [
    Size::new(32, "32B"),
    Size::new(1200, "1200B"),
    Size::new(1350, "1350B"),
    Size::new(16384, "16KB"),
];

/// [`SIZES`], plus one hash block and a file-sized input, for hashes and MACs.
pub const HASH_SIZES: [Size; 6] = [
    Size::new(32, "32B"),
    Size::new(64, "64B"),
    Size::new(1200, "1200B"),
    Size::new(1350, "1350B"),
    Size::new(8192, "8KB"),
    Size::new(16384, "16KB"),
];

/// One AEAD row: a message length and the AAD it is sealed under.
#[derive(Clone, Copy, Debug)]
pub struct Aead {
    pub size: Size,
    pub aad: &'static [u8],
}

impl Aead {
    pub const fn new(len: usize, name: &'static str, aad: &'static [u8]) -> Self {
        Self {
            size: Size::new(len, name),
            aad,
        }
    }

    /// Whether this row has no message bytes.
    pub fn is_empty(self) -> bool {
        self.size.len == 0
    }

    /// Message length in bytes.
    pub fn len(self) -> usize {
        self.size.len
    }
}

impl fmt::Display for Aead {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.size.fmt(f)
    }
}

/// A TLS 1.3 record's AAD length, which the sized rows seal under.
pub const AAD: &[u8] = &[0; 5];

/// QUIC's short-header AAD length.
pub const QUIC_AAD: &[u8] = &[0; 13];

/// The AEAD benches' rows: each of [`SIZES`] under a 5 B AAD, then lengths
/// between the 64 B and 1200 B the other rows time, where rind's AEADs switch
/// kernels, under QUIC's 13 B short-header AAD, so a threshold set wrong for
/// a CPU shows only here.
pub const AEAD_ROWS: [Aead; 7] = [
    Aead::new(32, "32B", AAD),
    Aead::new(1200, "1200B", AAD),
    Aead::new(1350, "1350B", AAD),
    Aead::new(16384, "16KB", AAD),
    Aead::new(128, "quic-128B", QUIC_AAD),
    Aead::new(256, "quic-256B", QUIC_AAD),
    Aead::new(512, "quic-512B", QUIC_AAD),
];

/// The AEAD rows, then QUIC's ACK-sized packets under its 13 B short header.
pub const GCM_ROWS: [Aead; 9] = [
    AEAD_ROWS[0],
    AEAD_ROWS[1],
    AEAD_ROWS[2],
    AEAD_ROWS[3],
    AEAD_ROWS[4],
    AEAD_ROWS[5],
    AEAD_ROWS[6],
    Aead::new(32, "quic-32B", QUIC_AAD),
    Aead::new(64, "quic-64B", QUIC_AAD),
];

/// The [`AEAD_ROWS`] a `dit_per_call` module times: a short token and a QUIC
/// packet, where the toggle is the largest and a typical share of a call.
pub const DIT_PER_CALL_AEAD_ROWS: [Aead; 2] = [AEAD_ROWS[0], AEAD_ROWS[2]];

/// rind's input, built with a [`rind::cpu::Dit`] guard its calls run under:
/// on a CPU with DIT, the report times rind as a caller holding it across its
/// calls, as MoQ does. Elsewhere the guard does nothing.
///
/// rind's rows are timed again without it, in a `dit_per_call` module on
/// aarch64 alone, the one architecture with DIT, so the report shows what a
/// caller holding no guard pays for rind setting DIT around each call. Where
/// the OS reports no DIT, as on GitHub's arm64 runners, they match the held
/// rows.
pub struct Dit<T> {
    input: T,
    _guard: rind::cpu::Dit,
}

impl<T> Dit<T> {
    /// Holds DIT on this thread, which runs the benchmark's calls, until the
    /// input drops.
    pub fn hold(input: T) -> Self {
        Self {
            _guard: rind::cpu::Dit::hold(),
            input,
        }
    }
}

/// The setup of a rind row with no input of its own: only the guard.
pub fn dit() -> Dit<()> {
    Dit::hold(())
}

impl<T> Deref for Dit<T> {
    type Target = T;

    fn deref(&self) -> &T {
        &self.input
    }
}

impl<T> DerefMut for Dit<T> {
    fn deref_mut(&mut self) -> &mut T {
        &mut self.input
    }
}

/// The nonce every AEAD row seals and opens under.
pub const NONCE: [u8; 12] = [0; 12];

/// A key, with the tag it opens under, and a ciphertext rind sealed under
/// the same key. Opening consumes its ciphertext, so [`restore`], each
/// row's `before` step, copies it back, untimed and uncounted, into a buffer
/// a whole number of 4 KiB pages after it. Two separate heap buffers can
/// instead land with the destination just past the source in a page, where
/// Zen 3 and 4 run the `rep movsb` that glibc's memcpy can pick for 16 KB
/// about 30x slower.
pub struct Open<K> {
    key: K,
    pub aad: &'static [u8],
    buf: Buf,
    stride: usize,
}

impl<K> Open<K> {
    /// Seals `row` with rind under `alg` and `key`, then makes the row's key
    /// from the tag.
    pub fn new(
        row: Aead,
        alg: &'static rind::aead::Algorithm,
        key: &[u8],
        make: impl FnOnce([u8; 16]) -> K,
    ) -> Self {
        Self::sealed(row.len(), row.aad, |buf| {
            let tag = rind::aead::Key::new(alg, key)
                .unwrap()
                .seal_in_place_separate_tag(
                    rind::aead::Nonce::assume_unique_for_key(NONCE),
                    &[row.aad],
                    buf,
                )
                .unwrap();
            make(tag.as_ref().try_into().unwrap())
        })
    }

    /// Seal an XChaCha20 message with the nonce chosen by rind. Keep the
    /// appended tag with the ciphertext so both libraries restore the same bytes.
    pub fn randomized(
        row: Aead,
        key: &[u8; 32],
        make: impl FnOnce(rind::aead::RandomizedNonceKey, rind::aead::RandomNonce) -> K,
    ) -> Self {
        let key = rind::aead::RandomizedNonceKey::new(key);
        let mut msg = vec![0; row.len()];
        let nonce = key.seal_in_place_append_tag(&[row.aad], &mut msg).unwrap();
        Self::sealed(msg.len(), row.aad, |buf| {
            buf.copy_from_slice(&msg);
            make(key, nonce)
        })
    }

    fn sealed(len: usize, aad: &'static [u8], seal: impl FnOnce(&mut [u8]) -> K) -> Self {
        let stride = len.next_multiple_of(4096);
        let mut buf = Buf::zeros(stride + len);
        Self {
            key: seal(&mut buf[..len]),
            aad,
            buf,
            stride,
        }
    }

    /// The key, the ciphertext, and the buffer it is opened in.
    pub fn parts(&mut self) -> (&mut K, &[u8], &mut [u8]) {
        let (ct, pt) = self.buf.split_at_mut(self.stride);
        (&mut self.key, &ct[..pt.len()], pt)
    }
}

/// Copies the ciphertext over the buffer the last call opened it in, as
/// swole's `before` step for every opening row. swole runs it before every
/// call, timed or counted, batched or not, outside the count and the clock.
/// Each row unwraps its open, so a call that found the last one's plaintext,
/// which fails authentication, fails the run.
///
/// libcrux opens out of place and needs no copy, but takes this step too:
/// swole's sampler times a row with a step one call at a time, and one
/// without a step a whole sample at once, so every row of a table gets the
/// same clock window, and the same buffers in cache when its call starts.
pub fn restore<K>(open: &mut Open<K>) {
    let (_, ct, pt) = open.parts();
    pt.copy_from_slice(ct);
}

/// [`restore`], for rind's rows, which hold their input under a DIT guard.
pub fn restore_dit<K>(open: &mut Dit<Open<K>>) {
    restore::<K>(open);
}

/// `fixed`, an ECDSA signature's big-endian r and s, each half of it, as the
/// DER `Ecdsa-Sig-Value` the `ASN1` algorithms take, as X.509 and TLS carry it.
pub fn der_signature(fixed: &[u8]) -> Vec<u8> {
    let (r, s) = fixed.split_at(fixed.len() / 2);
    let mut body = Vec::new();
    for half in [r, s] {
        let digits = match half.iter().position(|&b| b != 0) {
            Some(i) => &half[i..],
            None => &[0][..],
        };
        let pad = digits[0] & 0x80 != 0;
        body.push(0x02);
        der_len(&mut body, digits.len() + usize::from(pad));
        if pad {
            body.push(0);
        }
        body.extend_from_slice(digits);
    }
    let mut der = vec![0x30];
    der_len(&mut der, body.len());
    der.extend(body);
    der
}

/// Appends DER's encoding of `len`, which is under 256 for any curve's
/// signature.
fn der_len(out: &mut Vec<u8>, len: usize) {
    let len = u8::try_from(len).unwrap();
    if len >= 0x80 {
        out.push(0x81);
    }
    out.push(len);
}

/// Wycheproof's `rsa_pkcs1_1024_sig_gen_test.json`, the first SHA-1 case,
/// over the empty message.
pub const PUBLIC_KEY_1024: &[u8] = b"\x30\x81\x89\x02\x81\x81\x00\xd0\x94\x1e\x63\xa9\x80\xfa\x92\xfb\x25\xed\x4c\x7b\x33\x07\xf8\x27\x02\x30\x34\xae\x7f\x1a\x74\x91\xf0\x69\x9c\xa7\x60\x72\x85\xe6\x2a\xd8\xe9\x94\xba\xc2\x1b\x8b\x6e\x30\x5e\x33\x4f\x48\x74\x06\x7d\x28\xe3\x04\x23\x0d\xca\x7f\x0e\x85\xf7\xce\x59\x57\x70\xb6\xe0\x54\xc9\xf8\x44\xba\x86\xc0\x69\x6e\xeb\xa0\x76\x9d\x8d\x4a\x34\x7e\x8f\xe8\x5c\x72\x4a\xc1\xc4\x49\x94\xaf\x18\xa3\x9e\x71\x9f\x72\x1f\x1b\xc5\x0c\x46\xa3\x9e\x6c\x07\x5f\xcd\x16\x49\xf0\x1f\x22\x60\x8c\xe7\xdc\x69\x55\x50\x22\x58\x33\x69\x87\xd9\x02\x03\x01\x00\x01";
/// PKCS#1 v1.5 signature of the empty message.
pub const SIGNATURE_1024: &[u8] = b"\x03\xe6\x4d\x14\x8e\x05\x20\x1b\x02\x1f\xb5\xd3\xd7\x2a\xb6\xab\xd4\x29\x4b\xe6\xc1\x67\x32\x77\xba\x58\x22\xad\x2f\xe7\xce\x4b\xb2\x9a\xc5\x47\xb2\xfd\xf0\x9c\x28\x94\xea\x0e\x31\xe7\x6f\x1b\x3e\x19\x37\xdb\x91\xc3\x89\x46\x7e\x9a\x8a\xc7\xbe\x0a\x4f\x67\x44\x56\xf0\x1c\x5b\x4f\xa4\x27\x7a\x26\x02\x8b\x49\xb1\x6e\x25\x68\x98\x27\xd0\xa4\xb9\xf1\xc2\x5a\x63\x35\x0d\xc1\x51\x31\xda\x90\x8a\x05\xc7\xcf\xa8\xc0\x8a\x67\xac\x9e\xfe\x3b\x0c\xd0\x4a\xba\x7d\xb1\x20\x64\xcb\xc3\x67\x29\xea\xae\xc5\x40\xc4\xbc\x12";
