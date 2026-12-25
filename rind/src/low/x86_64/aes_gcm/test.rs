// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::*;
use crate::low::ct;
use crate::low::generic::ghash::gcm_model;
use crate::low::x86_64::adx_mux::tests::Rng;
use crate::low::x86_64::aes_gcm_vaes::VaesKernel;
use crate::low::x86_64::aes_gcm_vg::LazyVgKey;
use crate::low::x86_64::aes_nohw::NohwKey;
use crate::low::x86_64::cpu::{
    HaveAesHardware, HaveAvxMovbeForAesGcm, HaveSsse3, HaveVaesAvx2ForAesGcm,
};
use crate::low::x86_64::ct_sde;
use crate::low::x86_64::ghash::ClmulTable;
use crate::low::x86_64::ghash_nohw::NohwTable;
use crate::low::x86_64::ghash_ssse3_x86_64::Ssse3Table;
use crate::low::x86_64::vpaes_x86_64::VpaesKey;

// Separate the key sizes so nextest can schedule the ctgrind work
// independently. Each includes the Zen 5 seal and open crossovers.
#[test]
fn paths_match_128() {
    paths_match(16, &[512, 640, 768, 896, 1024], &[257, 449, 513]);
}

#[test]
fn paths_match_192() {
    paths_match(24, &[256, 384, 512, 640, 768], &[257]);
}

#[test]
fn paths_match_256() {
    paths_match(32, &[256, 449, 512, 705, 768], &[256]);
}

// AVX-512 hosts normally skip this tier entirely.
fn vaes_avx2(h: [u8; 16]) -> Option<GhashTable> {
    let token = HaveVaesAvx2ForAesGcm::check()?;
    let h = u128::from_be_bytes(h);
    let vaes = VaesKernel::avx2(h, token);
    let vale = AvxKernel::new(vaes.low_powers(), h, token.avx_movbe());
    Some(GhashTable::VaesAvx2(vaes, vale))
}

// Every other test sees only the path the CPU picks, so the slower ones are
// checked against it here, under a key `admin/ctgrind` keeps secret: the
// by-8 PCLMULQDQ kernel, which a CPU with AVX and MOVBE runs only for short
// messages, Vale's AES-GCM, vpaes with SSSE3 GHASH, SSE2 AES with integer
// GHASH, and on an AVX-512 CPU, VAES-AVX2, Zen 5's VG AES-GCM and
// rind's copies of BoringSSL's 512-bit kernels, which it replaces there.
// Each key size, and AAD and message lengths around the block, six-,
// eight-, and sixteen-block boundaries, the minimums of Vale's six-block
// loop, and where the AVX and VAES-AVX2 tiers hand over between Vale and
// by-8, both ways, with a tag wrong in either half, and one long enough to
// carry out of the counter's low byte. From 256 bytes, each count of the 1
// to 7 blocks the VAES-AVX2 kernels' tail takes after their 128-byte loop,
// or none, and from 2 KB, each count of the 0 to 3 whole vectors the
// AVX-512 kernels' tail takes after their 256-byte loop, with a partial
// vector and without.
fn paths_match(key_len: usize, seals: &[usize], opens: &[usize]) {
    let bytes = |n: usize, seed: u32| -> Vec<u8> {
        (0..n as u32)
            .map(|i| (i.wrapping_add(seed).wrapping_mul(0x9e3779b9) >> 24) as u8)
            .collect()
    };
    let mut key = bytes(key_len, 1);
    ct::secret_slice(&mut key);
    let fast = AesKey::new(&key);
    let h = fast.encrypt_block(&[0; 16]);
    let fast_table = GhashTable::new(u128::from_be_bytes(h));
    let mut zen5_edges = Vec::new();
    let mut slow = vec![(
        AesKey::Nohw(NohwKey::new(&key)),
        GhashTable::Nohw(NohwTable::new(&h)),
    )];
    if let Some(token) = HaveSsse3::check() {
        slow.push((
            AesKey::Vpaes(VpaesKey::new(&key, token)),
            GhashTable::Ssse3(Ssse3Table::new(&h, token)),
        ));
    }
    if let Some(hw) = HaveAesHardware::check() {
        let clmul = ClmulTable::new(u128::from_be_bytes(h), hw);
        slow.push((AesKey::new(&key), GhashTable::Clmul(clmul)));
        if let Some(token) = HaveAvxMovbeForAesGcm::check() {
            let h = u128::from_be_bytes(h);
            let clmul = ClmulTable::new(h, hw);
            let kernel = AvxKernel::new(clmul.clmul(), h, token);
            slow.push((AesKey::new(&key), GhashTable::Avx(clmul, kernel)));
        }
        if let Some(token) = HaveAvx512ForAesGcm::check() {
            if let Some(table) = vaes_avx2(h) {
                slow.push((AesKey::new(&key), table));
            }
            zen5_edges.extend_from_slice(seals);
            zen5_edges.extend_from_slice(opens);
            for zen5 in [false, true] {
                let mut table = GhashTableAvx512::new(u128::from_be_bytes(h), token);
                table.zen5 = zen5;
                table.vg = zen5.then(|| LazyVgKey::with(token.vg_anywhere()));
                slow.push((AesKey::new(&key), GhashTable::Avx512(table)));
            }
        }
    }

    // Around where the AVX and VAES-AVX2 tiers hand over between
    // Vale's AES-GCM and their own paths, and the AVX-512 tier
    // between by-16, rind's copies of BoringSSL's 512-bit kernels, and VG's.
    let crossovers = [
        AVX_VALE_SEAL_FROM,
        VAES_AVX2_MINIMUM_CIPHER_LEN,
        AVX512_KERNEL_MINIMUM_CIPHER_LEN,
        VG_FROM,
    ]
    .into_iter()
    .chain(zen5_edges)
    .flat_map(|n| [n.saturating_sub(1), n, n + 1]);
    let mut msg_lens = vec![
        0, 1, 15, 16, 17, 31, 32, 33, 47, 48, 49, 63, 64, 65, 255, 256, 257, 287, 288, 289, 304,
        320, 336, 368, 1000, 2048, 2049, 2112, 2120, 2176, 2240, 5000,
    ];
    // A TLS record's 16 KB, and a partial block, on VG's side.
    msg_lens.push(16384 + 17);
    // Exercise each by-8 tail with and without a partial block.
    for n in (80..=240).step_by(16) {
        msg_lens.extend([n - 1, n, n + 1]);
    }
    msg_lens.extend(crossovers);
    msg_lens.sort_unstable();
    msg_lens.dedup();

    for &msg_len in &msg_lens {
        // Only short messages can reach the fused path's eight-block
        // cutoff. Exercise both sides without multiplying bulk tests.
        let short = if msg_len <= 65 {
            &[5, 48, 49, 112, 113][..]
        } else {
            &[]
        };
        for aad_len in [0, 1, 13, 16, 17, 32]
            .into_iter()
            .chain(short.iter().copied())
        {
            let nonce = bytes(12, msg_len as u32).try_into().unwrap();
            let aad = bytes(aad_len, 2);
            let plain = bytes(msg_len, 3);

            let mut want = plain.clone();
            let want_tag = ct::into_public(seal(&fast, &fast_table, &nonce, &aad, &mut want));
            ct::public_slice(&mut want);
            for (key, table) in &slow {
                let mut got = plain.clone();
                let tag = ct::into_public(seal(key, table, &nonce, &aad, &mut got));
                ct::public_slice(&mut got);
                let what = format!("{key_len} {aad_len} {msg_len}");
                assert_eq!(got, want, "{what}");
                assert_eq!(tag, want_tag, "{what}");

                let valid = open(key, table, &nonce, &aad, &mut got, &want_tag);
                ct::public_slice(&mut got);
                assert!(ct::into_public(valid), "{what}");
                assert_eq!(got, plain, "{what}");

                for byte in [0, 15] {
                    let mut wrong = want_tag;
                    wrong[byte] ^= 1;
                    let mut got = want.clone();
                    let valid = open(key, table, &nonce, &aad, &mut got, &wrong);
                    assert!(!ct::into_public(valid), "{what}, byte {byte}");
                }
            }
        }
    }
}

// An IV other than 96 bits hashes to a counter block whose 32-bit
// counter may wrap within one message, as GCM's increment does mod 2^32
// without carrying into the rest of the block: on every path, at lengths
// that wrap within each kernel's loop and tail, or not at all. Last, a
// 17-byte IV's counter block, which is secret, as it hashes under the
// key, for `admin/ctgrind`.
#[test]
fn counter_wraps() {
    let bytes = |n: usize, seed: u32| -> Vec<u8> {
        (0..n as u32)
            .map(|i| (i.wrapping_add(seed).wrapping_mul(0x9e3779b9) >> 24) as u8)
            .collect()
    };
    // For each deterministic key below, solve (IV * H xor 128) * H = J0
    // in the GHASH field. The sixth message block wraps the low word.
    for (key_len, iv) in [
        (16, 0x88cfaa6f1ce0b7102e3ad7b7375a0eacu128),
        (24, 0xcde648a4571ade3c9b83b6786170a677),
        (32, 0x33d27cd58f7a10200531454d23b0e789),
    ] {
        let mut key = bytes(key_len, 1);
        ct::secret_slice(&mut key);
        let fast = AesKey::new(&key);
        let h = fast.encrypt_block(&[0; 16]);
        let mut paths = vec![(
            AesKey::Nohw(NohwKey::new(&key)),
            GhashTable::Nohw(NohwTable::new(&h)),
        )];
        if let Some(token) = HaveSsse3::check() {
            paths.push((
                AesKey::Vpaes(VpaesKey::new(&key, token)),
                GhashTable::Ssse3(Ssse3Table::new(&h, token)),
            ));
        }
        if let Some(hw) = HaveAesHardware::check() {
            let clmul = ClmulTable::new(u128::from_be_bytes(h), hw);
            paths.push((AesKey::new(&key), GhashTable::Clmul(clmul)));
        }
        if HaveAvx512ForAesGcm::check().is_some()
            && let Some(table) = vaes_avx2(h)
        {
            paths.push((AesKey::new(&key), table));
        }
        paths.push((fast, GhashTable::new(u128::from_be_bytes(h))));

        for (key, table) in &paths {
            let wrap = initial_counter(table, &iv.to_be_bytes());
            assert_eq!(ct::into_public(wrap), 0xffff_fffau128.to_be_bytes());
            // Starting at ffffff3f makes the first block after a 3 KiB
            // composed stride the one whose counter wraps to zero.
            let starts = [
                0xffff_ffffu32,
                0xffff_fffe,
                0xffff_ff3f,
                0xffff_ff00,
                0xffff_f000,
                7,
            ];
            for msg_len in [
                16, 17, 47, 63, 64, 65, 80, 81, 100, 127, 128, 129, 208, 209, 255, 256, 300, 1000,
                2400, 3071, 3072, 3073, 5000,
            ] {
                let counters = starts.map(|start| {
                    let mut y0: [u8; 16] = bytes(16, msg_len as u32).try_into().unwrap();
                    y0[12..].copy_from_slice(&start.to_be_bytes());
                    y0
                });
                let partial = initial_counter(table, &bytes(17, msg_len as u32));
                for (case, y0) in counters.into_iter().chain([wrap, partial]).enumerate() {
                    let aad = bytes(17, 2);
                    let plain = bytes(msg_len, 3);
                    let what = format!("{key_len} {case} {msg_len}");
                    let (mut want, want_tag) =
                        gcm_model(|b| key.encrypt_block(b), &y0, &aad, &plain);
                    ct::public_slice(&mut want);

                    let mut got = plain.clone();
                    let tag = tagged_from::<true>(key, table, y0, &aad, &mut got);
                    ct::public_slice(&mut got);
                    assert_eq!(got, want, "{what}");
                    assert_eq!(ct::into_public(tag), ct::into_public(want_tag), "{what}");

                    let tag = tagged_from::<false>(key, table, y0, &aad, &mut got);
                    ct::public_slice(&mut got);
                    assert_eq!(got, plain, "{what}");
                    assert_eq!(ct::into_public(tag), ct::into_public(want_tag), "{what}");
                }
            }
        }
    }
}

// The AVX-512 key setup, by-16 loop, rind's copies of BoringSSL's 512-bit
// kernels, both ways, with a secret key,
// nonce, AAD, and message, for `admin/ct-sde`. After short records
// with short and long AAD, each long message takes its
// path's 16-block loop and a masked tail of 12 blocks and 8 bytes, and the
// AAD the 512-bit GHASH and then a partial block.
#[test]
#[ignore = "admin/ct-sde runs it under Intel SDE"]
fn ct_sde_aes128_gcm() {
    trace_avx512(16);
}

#[test]
#[ignore = "admin/ct-sde runs it under Intel SDE"]
fn ct_sde_aes192_gcm() {
    trace_avx512(24);
}

#[test]
#[ignore = "admin/ct-sde runs it under Intel SDE"]
fn ct_sde_aes256_gcm() {
    trace_avx512(32);
}

fn trace_avx512(key_len: usize) {
    let mut rng = Rng(ct_sde::seed());
    let (key, mut table) = traced_key(&mut rng, key_len);
    let GhashTable::Avx512(avx512) = &mut table else {
        panic!("AVX-512 VAES");
    };
    // `ct_sde_aes_gcm_vg` traces VG's.
    avx512.vg = None;
    // Trace by-16 and the long VAES path before switching to Zen 5's
    // earlier VAES crossover, independently of the emulated CPU.
    avx512.zen5 = false;
    trace_short(&mut rng, &key, &table);
    traced_seal_open(&mut rng, &key, &table, AVX512_MINIMUM_CIPHER_LEN + 200, 300);
    traced_seal_open(
        &mut rng,
        &key,
        &table,
        AVX512_KERNEL_MINIMUM_CIPHER_LEN + 200,
        300,
    );
    let GhashTable::Avx512(avx512) = &mut table else {
        panic!("AVX-512 VAES");
    };
    avx512.zen5 = true;
    traced_seal_open(&mut rng, &key, &table, 512 + 73, 300);
    traced_seal_blocks(&mut rng, &key, &table, 512 + 64);
}

// VG's AES-GCM with its key preparation, both ways, then through a clone of
// the key and its prepared context, for each key size, with the same secrets.
#[test]
#[ignore = "admin/ct-sde runs it under Intel SDE"]
fn ct_sde_aes_gcm_vg() {
    let mut rng = Rng(ct_sde::seed());
    for key_len in [16, 24, 32] {
        let (key, mut table) = traced_key(&mut rng, key_len);
        let GhashTable::Avx512(avx512) = &mut table else {
            panic!("AVX-512 VAES");
        };
        // From its length, as on Zen 5, whichever CPU SDE emulates.
        avx512.vg = Some(LazyVgKey::with(avx512.token.vg_anywhere()));
        avx512.zen5 = true;
        traced_seal_open(&mut rng, &key, &table, VG_FROM + 200, 300);
        // A clone seals and opens with its copy of VG's context.
        let (key, table) = ct_sde::traced(|| (key.clone(), table.clone()));
        traced_seal_open(&mut rng, &key, &table, VG_FROM + 200, 300);
    }
}

// The VAES-AVX2 key setup and rind's copies of BoringSSL's 256-bit kernels, both ways, for
// each key size and the same short records. The long message takes the 8-block
// loop and a tail of 7 blocks, then a partial block of 8 bytes.
#[test]
#[ignore = "admin/ct-sde runs it under Intel SDE"]
fn ct_sde_aes_gcm_vaes_avx2() {
    let mut rng = Rng(ct_sde::seed());
    let len = VAES_AVX2_MINIMUM_CIPHER_LEN + 7 * 16 + 8;
    for key_len in [16, 24, 32] {
        let (key, table) = traced_key(&mut rng, key_len);
        assert!(matches!(table, GhashTable::VaesAvx2(..)), "VAES-AVX2");
        trace_short(&mut rng, &key, &table);
        traced_seal_open(&mut rng, &key, &table, len, 300);
        traced_seal_blocks(&mut rng, &key, &table, len - 8);
    }
}

fn bytes(rng: &mut Rng, n: usize) -> Vec<u8> {
    (0..n).map(|_| rng.next() as u8).collect()
}

/// Makes the key and GHASH table for a secret key, traced.
fn traced_key(rng: &mut Rng, key_len: usize) -> (AesKey, GhashTable) {
    let key = bytes(rng, key_len);
    ct_sde::traced(|| {
        let key = AesKey::new(&key);
        let h = key.encrypt_block(&[0; 16]);
        (key, GhashTable::new(u128::from_be_bytes(h)))
    })
}

// Cross the SSE short cutoff and by-8's first chunk with a QUIC header.
// AES-192 also covers opens that bypass Vale on VAES-AVX2.
fn trace_short(rng: &mut Rng, key: &AesKey, table: &GhashTable) {
    for len in [63, 65, 96, 97, 127, 128, 129, 224, 225, 255] {
        traced_seal_open(rng, key, table, len, 13);
    }
    traced_seal_open(rng, key, table, 255, 32);
    traced_seal_open(rng, key, table, 65, 300);
}

/// Seals and opens a secret message under a secret nonce and AAD.
fn traced_seal_open(rng: &mut Rng, key: &AesKey, table: &GhashTable, len: usize, aad_len: usize) {
    let nonce = bytes(rng, 12).try_into().unwrap();
    let aad = bytes(rng, aad_len);
    let mut msg = bytes(rng, len);
    let tag = ct_sde::traced(|| seal(key, table, &nonce, &aad, &mut msg));
    ct_sde::traced(|| open(key, table, &nonce, &aad, &mut msg, &tag));
}

/// Seals secret whole blocks of a longer message into a secret GHASH state.
fn traced_seal_blocks(rng: &mut Rng, key: &AesKey, table: &GhashTable, len: usize) {
    let nonce = bytes(rng, 12).try_into().unwrap();
    let mut xi = bytes(rng, 16).try_into().unwrap();
    let mut blocks = bytes(rng, len);
    let taken = ct_sde::traced(|| seal_blocks(key, table, &nonce, 2, &mut xi, &mut blocks));
    assert!(taken, "a stitched kernel");
}
