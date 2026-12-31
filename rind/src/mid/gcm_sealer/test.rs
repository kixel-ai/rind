// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::*;
use crate::low::ct;

// Each key size, a secret message sealed in pieces of each size, against the
// one-shot seal: pieces under, at, and past a block, and past a chunk of
// counter mode. Under `admin/ctgrind`, which keeps the key and message
// secret, it also checks sealing in pieces is constant time in both.
#[test]
fn pieces_match_one_shot() {
    let msg: Vec<u8> = (0..3300u32)
        .map(|i| (i.wrapping_mul(0x9e37_79b9) >> 24) as u8)
        .collect();
    let (nonce, aad) = ([9; 12], b"seventeen bytes!!");
    for key_len in [16, 24, 32] {
        let key = AesGcm::new(&[0x5a; 32][..key_len]);
        for len in [0, 1, 15, 16, 17, 100, 3300] {
            let mut want = msg[..len].to_vec();
            let mut want_tag = [0; 16];
            key.encrypt(&nonce, aad, &mut want, &mut want_tag).unwrap();

            for piece in [1, 7, 16, 33, 3100] {
                let mut got = msg[..len].to_vec();
                ct::secret_slice(&mut got);
                let mut sealer = State::new(&key, &nonce, &[aad]).unwrap();
                for chunk in got.chunks_mut(piece) {
                    sealer.update(&key, chunk).unwrap();
                    sealer.update(&key, &mut []).unwrap();
                }
                let tag = sealer.finish(&key);
                assert_eq!(
                    (got.as_slice(), tag),
                    (want.as_slice(), want_tag),
                    "{key_len} {len} {piece}"
                );
            }
        }
    }
}

// The limit is the one-shot seal's, and a piece that would pass it fails,
// unchanged, while one that reaches it seals, its last block's counter
// 2^32 - 1.
#[test]
fn refuses_past_limit() {
    #[cfg(target_pointer_width = "64")]
    {
        assert_eq!(check_gcm_lengths(0, MAX_LEN as usize), Ok(()));
        assert_eq!(
            check_gcm_lengths(0, MAX_LEN as usize + 1),
            Err(Error::WrongLength)
        );
    }

    let key = AesGcm::new(&[1; 16]);
    let mut sealer = State::new(&key, &[0; 12], &[]).unwrap();
    // As far as the message so far takes the counter: ceil(len / 16)
    // blocks from 2.
    sealer.len = MAX_LEN - 17;
    sealer.counter = u32::MAX;
    let mut piece = [7u8; 18];
    assert_eq!(sealer.update(&key, &mut piece), Err(Error::WrongLength));
    assert_eq!(piece, [7; 18]);
    sealer.update(&key, &mut piece[..17]).unwrap();
    sealer.update(&key, &mut []).unwrap();
    assert_eq!(sealer.update(&key, &mut [0]), Err(Error::WrongLength));
}

// Associated data in parts, against the one-shot calls over its concatenation,
// under IVs of 96 bits and not, with whole and short tags: parts that are empty,
// and that end inside, at, and past a block. Under `admin/ctgrind`, which keeps
// the key and message secret, it also checks that opening and sealing with parts
// are constant time.
#[test]
fn parts_match_one_shot() {
    let bytes: Vec<u8> = (0..3300u32)
        .map(|i| (i.wrapping_mul(0x9e37_79b9) >> 24) as u8)
        .collect();
    let aads: [&[usize]; 9] = [
        &[],
        &[0, 0],
        &[1, 0, 14],
        &[8, 8],
        &[12, 4, 1],
        &[16, 16],
        &[15, 1, 16, 7],
        &[5, 30, 0, 64, 2],
        &[1; 40],
    ];
    for key_len in [16, 24, 32] {
        let key = AesGcm::new(&[0x5a; 32][..key_len]);
        for lens in aads {
            let mut rest = &bytes[..];
            let parts: Vec<&[u8]> = lens
                .iter()
                .map(|&len| rest.split_off(..len).unwrap())
                .collect();
            let whole = parts.concat();

            for (iv, tag_len) in [(12, 16), (12, 12), (8, 16), (16, 4), (60, 16)] {
                let iv = &bytes[100..100 + iv];
                for len in [0, 1, 15, 16, 17, 100, 3072, 3300] {
                    let mut want = bytes[..len].to_vec();
                    let mut want_tag = vec![0; tag_len];
                    key.encrypt_any(iv, &whole, &mut want, &mut want_tag)
                        .unwrap();

                    let mut got = bytes[..len].to_vec();
                    ct::secret_slice(&mut got);
                    let mut tag = vec![0; tag_len];
                    seal_parts(&key, iv, &parts, &mut got, &mut tag).unwrap();
                    let what = format!("{key_len} {lens:?} {} {tag_len} {len}", iv.len());
                    assert_eq!((&got, &tag), (&want, &want_tag), "{what}");

                    open_parts(&key, iv, &parts, &mut got, &tag).unwrap();
                    assert_eq!(got, bytes[..len], "{what}");

                    tag[tag_len - 1] ^= 1;
                    assert_eq!(
                        open_parts(&key, iv, &parts, &mut want, &tag),
                        Err(Error::DecryptFailed)
                    );
                    assert!(want.iter().all(|b| *b == 0), "{what}");
                }
            }
        }
    }
}

// A counter block hashed from the IV may start anywhere, so the counter wraps
// within its 32 bits, wherever a chunk ends.
#[test]
fn parts_counter_wraps() {
    let key = AesGcm::new(&[3; 16]);
    // An IV whose counter wraps within the message, found by search.
    let len = 1 << 20;
    let iv = (0u64..)
        .map(u64::to_le_bytes)
        .find(|iv| {
            // The search branches on the counter, which the key derives.
            let counter = ct::into_public(initial_counter(&key, iv).1);
            counter > u32::MAX - (len as u32 / 16) + 8
        })
        .unwrap();
    let mut want = vec![7; len];
    let mut got = want.clone();
    let (mut want_tag, mut tag) = ([0; 16], [0; 16]);
    key.encrypt_any(&iv, b"aad", &mut want, &mut want_tag)
        .unwrap();
    seal_parts(&key, &iv, &[b"a", b"ad"], &mut got, &mut tag).unwrap();
    assert!(got == want);
    assert_eq!(tag, want_tag);
}
