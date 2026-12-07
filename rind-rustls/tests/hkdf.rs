//! TLS 1.3's HKDF, every method and error checked against rustls's aws-lc-rs
//! provider, and no pseudorandom key left on the heap.
//!
//! The heap check uses rind-rcgen's method: an allocator that, while armed
//! with a secret, counts each freed block still holding it. It reads blocks
//! as they are freed, which is not sound in theory; `detects_a_leak` checks
//! that it catches the leak rustls's `HkdfUsingHmac` makes in practice.

// aws-lc-rs and ring do not build for wasm.
#![cfg(not(target_family = "wasm"))]

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use rustls::SupportedCipherSuite;
use rustls::crypto::tls13::{Hkdf, HkdfUsingHmac, OkmBlock};
use rustls::crypto::{aws_lc_rs, hmac};

/// Each TLS 1.3 HKDF, beside aws-lc-rs's for the same hash.
fn pairs() -> [(&'static dyn Hkdf, &'static dyn Hkdf); 2] {
    let hkdf = |suite| match suite {
        SupportedCipherSuite::Tls13(suite) => suite.hkdf_provider,
        SupportedCipherSuite::Tls12(_) => unreachable!(),
    };
    [
        (
            hkdf(rind_rustls::cipher_suite::TLS13_AES_128_GCM_SHA256),
            hkdf(aws_lc_rs::cipher_suite::TLS13_AES_128_GCM_SHA256),
        ),
        (
            hkdf(rind_rustls::cipher_suite::TLS13_AES_256_GCM_SHA384),
            hkdf(aws_lc_rs::cipher_suite::TLS13_AES_256_GCM_SHA384),
        ),
    ]
}

/// Bytes unlikely to appear anywhere else.
fn distinct<const N: usize>(start: u8) -> [u8; N] {
    core::array::from_fn(|i| start.wrapping_add((i as u8).wrapping_mul(29)))
}

/// Salts rustls passes (none, or a hash output), and the empty and
/// longer-than-a-block ones HMAC treats specially.
const SALTS: [Option<&[u8]>; 5] = [
    None,
    Some(b""),
    Some(&[0x11; 32]),
    Some(&[0x22; 48]),
    Some(&[0x33; 200]),
];

const SECRETS: [&[u8]; 4] = [b"", &[0x44; 32], &[0x55; 48], &[0x66; 200]];

const INFOS: [&[&[u8]]; 3] = [
    &[],
    &[b"tls13 key"],
    &[b"\x00\x10", b"tls13 ", b"iv", b"\x00"],
];

/// Compares every expansion of `ours` with `theirs`'s, including the lengths
/// HKDF-Expand refuses.
fn same_expander(
    ours: &dyn rustls::crypto::tls13::HkdfExpander,
    theirs: &dyn rustls::crypto::tls13::HkdfExpander,
) {
    assert_eq!(ours.hash_len(), theirs.hash_len());
    let hash_len = ours.hash_len();
    for info in INFOS {
        assert_eq!(
            ours.expand_block(info).as_ref(),
            theirs.expand_block(info).as_ref()
        );
        for len in [
            0,
            1,
            16,
            hash_len - 1,
            hash_len,
            hash_len + 1,
            255 * hash_len,
            255 * hash_len + 1,
        ] {
            let (mut a, mut b) = (vec![0xaa; len], vec![0xaa; len]);
            let (ours, theirs) = (
                ours.expand_slice(info, &mut a),
                theirs.expand_slice(info, &mut b),
            );
            assert_eq!(ours.is_ok(), theirs.is_ok(), "length {len}");
            assert_eq!(ours.is_ok(), len <= 255 * hash_len, "length {len}");
            assert_eq!(a, b, "length {len}");
        }
    }
}

#[test]
fn extract_from_secret() {
    for (ours, theirs) in pairs() {
        for salt in SALTS {
            for secret in SECRETS {
                same_expander(
                    &*ours.extract_from_secret(salt, secret),
                    &*theirs.extract_from_secret(salt, secret),
                );
            }
        }
    }
}

#[test]
fn extract_from_zero_ikm() {
    for (ours, theirs) in pairs() {
        for salt in SALTS {
            same_expander(
                &*ours.extract_from_zero_ikm(salt),
                &*theirs.extract_from_zero_ikm(salt),
            );
        }
    }
}

#[test]
fn expander_for_okm() {
    for (ours, theirs) in pairs() {
        for len in [0, 1, 32, 48, OkmBlock::MAX_LEN] {
            let okm = OkmBlock::new(&distinct::<{ OkmBlock::MAX_LEN }>(7)[..len]);
            same_expander(
                &*ours.expander_for_okm(&okm),
                &*theirs.expander_for_okm(&okm),
            );
        }
    }
}

#[test]
fn hmac_sign() {
    for (ours, theirs) in pairs() {
        for len in [0, 1, 32, 48, OkmBlock::MAX_LEN] {
            let key = OkmBlock::new(&distinct::<{ OkmBlock::MAX_LEN }>(9)[..len]);
            for message in SECRETS {
                assert_eq!(
                    ours.hmac_sign(&key, message).as_ref(),
                    theirs.hmac_sign(&key, message).as_ref()
                );
            }
        }
    }
}

#[test]
fn fips() {
    for (ours, theirs) in pairs() {
        assert_eq!(ours.fips(), theirs.fips());
    }
}

/// How many bytes of a secret the allocator looks for.
const NEEDLE_LEN: usize = 16;

/// The secret being watched for, if any.
static NEEDLE: Mutex<Option<[u8; NEEDLE_LEN]>> = Mutex::new(None);
/// Blocks freed while still holding the needle.
static LEAKS: AtomicUsize = AtomicUsize::new(0);

struct Scan;

// SAFETY: forwards every call to `System`, and only reads a block it is
// about to free; the module documentation explains what that read risks.
unsafe impl GlobalAlloc for Scan {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: the caller's contract, passed on.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // Locking allocates nothing, so this cannot recurse.
        if let Some(needle) = *NEEDLE.lock().unwrap_or_else(|e| e.into_inner()) {
            // The last `NEEDLE_LEN` bytes read, oldest first.
            let mut window = [0u8; NEEDLE_LEN];
            for i in 0..layout.size() {
                window.copy_within(1.., 0);
                // SAFETY: `ptr` is `layout.size()` bytes that `System` keeps
                // allocated until the call below.
                window[NEEDLE_LEN - 1] = unsafe { ptr.add(i).read_volatile() };
                if i + 1 >= NEEDLE_LEN && window == needle {
                    LEAKS.fetch_add(1, Ordering::Relaxed);
                    break;
                }
            }
        }
        // SAFETY: the caller's contract, passed on.
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static ALLOCATOR: Scan = Scan;

/// Serializes the heap checks, which share the allocator's needle.
static SERIAL: Mutex<()> = Mutex::new(());

/// Counts the blocks freed while `op` runs that still hold the first bytes
/// of `secret`.
fn leaks(secret: &[u8], op: impl FnOnce()) -> usize {
    let _serial = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let needle = secret[..NEEDLE_LEN].try_into().unwrap();
    LEAKS.store(0, Ordering::Relaxed);
    *NEEDLE.lock().unwrap() = Some(needle);
    op();
    *NEEDLE.lock().unwrap() = None;
    LEAKS.load(Ordering::Relaxed)
}

/// HKDF-Extract's pseudorandom key, HMAC keyed with the salt.
fn prk(algorithm: &'static rind::hmac::Algorithm, salt: &[u8], secret: &[u8]) -> Vec<u8> {
    rind::hmac::sign(&rind::hmac::Key::new(algorithm, salt), secret)
        .as_ref()
        .to_vec()
}

/// Extracts from `secret` under `salt`, expands, and drops the expander.
fn extract_and_drop(hkdf: &dyn Hkdf, salt: &[u8], secret: &[u8]) {
    let expander = hkdf.extract_from_secret(Some(salt), secret);
    expander.expand_block(&[b"info"]);
    let mut out = [0u8; 100];
    expander.expand_slice(&[b"info"], &mut out).unwrap();
}

/// rustls's generic HKDF, over rind's HMAC as rind-rustls used it before.
struct RindHmac(&'static rind::hmac::Algorithm);

impl hmac::Hmac for RindHmac {
    fn with_key(&self, key: &[u8]) -> Box<dyn hmac::Key> {
        Box::new(RindKey(rind::hmac::Key::new(self.0, key)))
    }

    fn hash_output_len(&self) -> usize {
        self.0.tag_len()
    }
}

struct RindKey(rind::hmac::Key);

impl hmac::Key for RindKey {
    fn sign_concat(&self, first: &[u8], middle: &[&[u8]], last: &[u8]) -> hmac::Tag {
        let mut ctx = rind::hmac::Context::with_key(&self.0);
        ctx.update(first);
        for m in middle {
            ctx.update(m);
        }
        ctx.update(last);
        hmac::Tag::new(ctx.sign().as_ref())
    }

    fn tag_len(&self) -> usize {
        self.0.algorithm().tag_len()
    }
}

/// The check sees the pseudorandom key `HkdfUsingHmac` frees unwiped, so a
/// clean result means something.
#[test]
fn detects_a_leak() {
    let (salt, secret): ([u8; 32], [u8; 32]) = (distinct(1), distinct(2));
    let generic = HkdfUsingHmac(&RindHmac(&rind::hmac::HMAC_SHA256));
    let prk = prk(&rind::hmac::HMAC_SHA256, &salt, &secret);
    assert!(leaks(&prk, || extract_and_drop(&generic, &salt, &secret)) > 0);
}

#[test]
fn no_heap_prk() {
    let algorithms = [&rind::hmac::HMAC_SHA256, &rind::hmac::HMAC_SHA384];
    for ((ours, _), algorithm) in pairs().into_iter().zip(algorithms) {
        let (salt, secret): ([u8; 48], [u8; 48]) = (distinct(3), distinct(4));
        let key = prk(algorithm, &salt, &secret);
        assert_eq!(leaks(&key, || extract_and_drop(ours, &salt, &secret)), 0);

        let zeroes = vec![0; algorithm.tag_len()];
        let key = prk(algorithm, &salt, &zeroes);
        let zero_ikm = || {
            ours.extract_from_zero_ikm(Some(&salt))
                .expand_block(&[b"info"]);
        };
        assert_eq!(leaks(&key, zero_ikm), 0);

        let okm: [u8; 48] = distinct(5);
        let okm = &okm[..algorithm.tag_len()];
        let for_okm = || {
            let expander = ours.expander_for_okm(&OkmBlock::new(okm));
            expander.expand_block(&[b"info"]);
            ours.hmac_sign(&OkmBlock::new(okm), b"message");
        };
        assert_eq!(leaks(okm, for_okm), 0);
    }
}
