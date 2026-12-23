// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
// Originally from cifra

use chacha20::cipher::{KeyIvInit, StreamCipher, StreamCipherSeek};

use super::*;
use crate::low::ct;

/// RustCrypto's ChaCha20 from `nonce`'s block counter, which shares no
/// code with `cipher`.
fn reference(key: &[u8; 32], nonce: &[u8; 16], buffer: &mut [u8]) {
    let (counter, nonce) = nonce.split_at(4);
    let mut c = chacha20::ChaCha20::new_from_slices(key, nonce).unwrap();
    c.seek(u64::from(u32::from_le_bytes(counter.try_into().unwrap())) * 64);
    c.apply_keystream(buffer);
}

type Path = fn(&ChaCha20, &mut [u8]);

/// Each of `cipher`'s paths the CPU can run, by name, on its own.
fn paths() -> Vec<(&'static str, Path)> {
    let mut paths: Vec<(&'static str, Path)> = vec![
        ("scalar", |c, b| cipher_scalar(&c.key, &c.counter_nonce, b)),
        ("VG NEON", |c, b| {
            cipher_vg(None, &c.key, &c.counter_nonce, b)
        }),
    ];
    if HaveSve2::check().is_some() {
        paths.push(("VG SVE2", |c, b| {
            cipher_vg(HaveSve2::check(), &c.key, &c.counter_nonce, b)
        }));
    }
    paths
}

// Every length through each routine's wide loops, narrower blocks, and
// partial block, on `cipher`, then 200 bytes more from the next block,
// and on each path alone, against RustCrypto's, under a key
// `admin/ctgrind` keeps secret from rind. Valgrind hides SVE2, so ctgrind
// checks the scalar and NEON paths, `ct_qemu_chacha20` VG's SVE2 routine, and
// `ct_binsec_chacha20_vg` both VG wrappers.
#[test]
fn paths_match() {
    // The reference's own copy, which ctgrind does not mark.
    let public_key = core::array::from_fn(|i| i as u8);
    let mut key = public_key;
    ct::secret_slice(&mut key);
    let nonce: [u8; 16] = core::array::from_fn(|i| (i * 7) as u8);
    let base = ChaCha20::new(&key, &nonce);
    for len in 0..=1700 {
        let mut want = vec![0x5a; len + 200];
        let (first, second) = want.split_at_mut(len);
        reference(&public_key, &nonce, first);
        let mut next = nonce;
        let counter = u32::from_le_bytes(nonce[..4].try_into().unwrap());
        next[..4].copy_from_slice(&(counter + len.div_ceil(64) as u32).to_le_bytes());
        reference(&public_key, &next, second);

        let mut c = ChaCha20::new(&key, &nonce);
        let mut got = vec![0x5a; len + 200];
        ct::secret_slice(&mut got);
        let (first, second) = got.split_at_mut(len);
        c.cipher(first);
        c.cipher(second);
        ct::public_slice(&mut got);
        assert_eq!(got, want, "{len} bytes, then 200");

        for (name, path) in paths() {
            let mut got = vec![0x5a; len];
            ct::secret_slice(&mut got);
            path(&base, &mut got);
            ct::public_slice(&mut got);
            assert_eq!(got, want[..len], "{name}, {len} bytes");
        }
    }
}

/// verified-garbage's routines refuse a keystream past block 2^32 - 1,
/// which rind's callers never ask for, so the call panics rather than
/// return the buffer unencrypted; the last block itself is allowed.
#[test]
fn vg_counter_limit() {
    let nonce = [u32::MAX, 0, 0, 0];
    for sve2 in [None, HaveSve2::check()] {
        let mut last = [0u8; 64];
        cipher_vg(sve2, &[0; 8], &nonce, &mut last);
        assert_ne!(last, [0; 64]);
        let mut past = [0u8; 65];
        let refused = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
            cipher_vg(sve2, &[0; 8], &nonce, &mut past)
        }));
        assert!(refused.is_err());
        assert_eq!(past, [0; 65]);
    }
}

// Valgrind hides SVE2, so `admin/ctgrind` never reaches VG's SVE2
// routine; `admin/ct-qemu` traces both of VG's routines here instead,
// under qemu-aarch64's `max` CPU, with a secret key, nonce, and message.
// The block counter is public, and VG's contract lets the time depend on
// it. These lengths reach each routine's wide loop, its narrower blocks,
// and a partial block.
#[test]
#[ignore = "admin/ct-qemu runs it under qemu"]
fn ct_qemu_chacha20() {
    use crate::low::ct_qemu;

    let sve2 = HaveSve2::check().expect("SVE2");
    let seed = ct_qemu::seed().to_le_bytes();
    let bytes = |n| seed.iter().cycle().take(n).copied().collect::<Vec<u8>>();
    let key = words::<32, 8>(&bytes(32).try_into().unwrap());
    let mut nonce = words::<16, 4>(&bytes(16).try_into().unwrap());
    nonce[0] = 1;
    for len in [37, 64, 130, 300, 520, 777, 1024 + 512 + 3 * 64 + 9] {
        let mut msg = bytes(len);
        ct_qemu::traced(|| cipher_vg(Some(sve2), &key, &nonce, &mut msg));
        ct_qemu::traced(|| cipher_vg(None, &key, &nonce, &mut msg));
    }
}

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_chacha20_vg() {
    crate::low::force_vg_contracts();
    crate::low::ct_binsec::checked(|| {
        let mut nonce = ct::into_secret([2; 16]);
        nonce[..4].copy_from_slice(&3u32.to_le_bytes());
        let mut cipher = ChaCha20::new(&ct::into_secret([1; 32]), &nonce);
        assert!(cipher.sve2.is_some());
        for sve2 in [None, cipher.sve2] {
            cipher.sve2 = sve2;
            let mut msg = ct::into_secret([4; 257]);
            cipher.cipher(&mut msg);
            core::hint::black_box(msg);
        }
    });
}
