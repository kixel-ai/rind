// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::*;
use crate::low::ct;

fn bytes(n: u32, seed: u32) -> Vec<u8> {
    (0..n)
        .map(|i| (i.wrapping_add(seed).wrapping_mul(0x9e37_79b9) >> 24) as u8)
        .collect()
}

// Each key size, a secret message under 96-bit and other IVs and full and cut
// tags, its AAD split before, at, and past a block's end and into empty
// pieces, against the AAD joined. Under `admin/ctgrind`, which keeps the key
// and message secret, it also checks both directions are constant time in
// them, and in the counter an IV other than 96 bits hashes to.
#[test]
fn pieces_match_joined() {
    let aad = bytes(67, 1);
    for key_len in [16, 24, 32] {
        let key = AesGcm::new(&[0x5a; 32][..key_len]);
        for (iv_len, tag_len) in [(12, 16), (12, 4), (1, 16), (17, 12)] {
            let iv = bytes(iv_len, 2);
            // 3073 bytes pass a chunk of counter mode.
            for len in [0, 1, 16, 100, 3073] {
                let msg = bytes(len, 3);
                for cuts in [
                    &[][..],
                    &[0],
                    &[1, 2, 3],
                    &[13, 18],
                    &[16, 32],
                    &[15, 15, 33, 64],
                    &[67],
                ] {
                    let what = format!("{key_len} {iv_len} {tag_len} {len} {cuts:?}");
                    let mut pieces = Vec::new();
                    let mut start = 0;
                    for &cut in cuts {
                        pieces.push(&aad[start..cut]);
                        start = cut;
                    }
                    pieces.push(&aad[start..]);

                    let mut want = msg.clone();
                    let mut want_tag = vec![0; tag_len];
                    key.encrypt_any(&iv, &aad, &mut want, &mut want_tag)
                        .unwrap();

                    let mut got = msg.clone();
                    ct::secret_slice(&mut got);
                    let mut tag = vec![0; tag_len];
                    encrypt(&key, &iv, &pieces, &mut got, &mut tag).unwrap();
                    assert_eq!((&got, &tag), (&want, &want_tag), "{what}");

                    decrypt(&key, &iv, &pieces, &mut got, &tag).unwrap();
                    assert_eq!(got, msg, "{what}");

                    tag[tag_len - 1] ^= 1;
                    assert_eq!(
                        decrypt(&key, &iv, &pieces, &mut want, &tag),
                        Err(Error::DecryptFailed),
                        "{what}"
                    );
                    assert!(want.iter().all(|&byte| byte == 0), "{what}");
                }
            }
        }
    }
}

// An IV's hash reaches the 32-bit counter's wrap too rarely to test, so the
// counter mode it takes is checked there by itself.
#[test]
fn secret_counter_wraps() {
    for key_len in [16, 24, 32] {
        let key = AesGcm::new(&[7; 32][..key_len]);
        for counter in [0, u32::MAX - 15, u32::MAX - 3, u32::MAX] {
            for len in [1, 16, 64, 100, 513] {
                let mut want = bytes(len, counter);
                let mut got = want.clone();
                key.ctr(&[3; 12], counter, &mut want);

                let mut secret = counter.to_be_bytes();
                ct::secret_slice(&mut secret);
                key.ctr_secret_counter(&[3; 12], u32::from_be_bytes(secret), &mut got);

                ct::public_slice(&mut want);
                ct::public_slice(&mut got);
                assert_eq!(got, want, "{key_len} {counter} {len}");
            }
        }
    }
}

#[test]
fn refuses_empty_iv() {
    let key = AesGcm::new(&[1; 16]);
    let (mut msg, mut tag) = ([7; 3], [0; 16]);
    assert_eq!(
        encrypt(&key, &[], &[&[1], &[2]], &mut msg, &mut tag),
        Err(Error::WrongLength)
    );
    assert_eq!(
        decrypt(&key, &[], &[&[1], &[2]], &mut msg, &tag),
        Err(Error::WrongLength)
    );
    assert_eq!(msg, [7; 3]);
}
