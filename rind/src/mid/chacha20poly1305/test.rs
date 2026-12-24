// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::mem::ManuallyDrop;

use super::*;
use crate::low::ct;

// A secret message sealed in pieces of each size, against the one-shot seal:
// pieces under, at, and past a ChaCha20 block, a group of them, and a Poly1305
// block. Under `admin/ctgrind`, which keeps the key and message secret, it also
// checks sealing in pieces is constant time in both.
#[test]
fn pieces_match_one_shot() {
    let msg: Vec<u8> = (0..1100u32)
        .map(|i| (i.wrapping_mul(0x9e37_79b9) >> 24) as u8)
        .collect();
    let (nonce, aad) = ([9; 12], b"seventeen bytes!!");
    let key = ChaCha20Poly1305::new([0x5a; 32]);
    for len in [0, 1, 15, 16, 17, 63, 64, 65, 1100] {
        let mut want = msg[..len].to_vec();
        let mut want_tag = [0; 16];
        key.encrypt(&nonce, aad, &mut want, &mut want_tag).unwrap();

        for piece in [1, 7, 16, 33, 64, 100, 700, 1050] {
            let mut got = msg[..len].to_vec();
            ct::secret_slice(&mut got);
            let mut sealer = ChaCha20Poly1305Sealer::new(&key, &nonce, &[aad]).unwrap();
            for chunk in got.chunks_mut(piece) {
                sealer.update(chunk).unwrap();
                sealer.update(&mut []).unwrap();
            }
            let tag = sealer.finish();
            assert_eq!(
                (got.as_slice(), tag),
                (want.as_slice(), want_tag),
                "{len} {piece}"
            );
        }
    }
}

// A secret message whose AAD is split before, at, and past a Poly1305
// block's end and into empty pieces, against the AAD joined. Under
// `admin/ctgrind`, it also checks both directions are constant time in the
// key and message.
#[test]
fn aad_pieces_match_joined() {
    let aad: Vec<u8> = (0..67).collect();
    let nonce = [9; 12];
    let key = ChaCha20Poly1305::new([0x5a; 32]);
    for len in [0, 1, 16, 64, 1100] {
        let msg = vec![0x33; len];
        for (a, b) in [(0, 0), (1, 3), (13, 18), (16, 32), (15, 15), (33, 67)] {
            let pieces = [&aad[..a], &aad[a..b], &aad[b..]];
            let (mut want, mut want_tag) = (msg.clone(), [0; 16]);
            key.encrypt(&nonce, &aad, &mut want, &mut want_tag).unwrap();

            let (mut got, mut tag) = (msg.clone(), [0; 16]);
            ct::secret_slice(&mut got);
            key.encrypt_pieces(&nonce, &pieces, &mut got, &mut tag)
                .unwrap();
            assert_eq!((&got, tag), (&want, want_tag), "{len} {a} {b}");
            key.decrypt_pieces(&nonce, &pieces, &mut got, &tag).unwrap();
            assert_eq!(got, msg, "{len} {a} {b}");

            tag[15] ^= 1;
            assert_eq!(
                key.decrypt_pieces(&nonce, &pieces, &mut want, &tag),
                Err(Error::DecryptFailed)
            );
            assert_eq!(want, vec![0; len]);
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
        assert_eq!(check_counter(1, MAX_LEN as usize), Ok(()));
        assert_eq!(
            check_counter(1, MAX_LEN as usize + 1),
            Err(Error::WrongLength)
        );
    }

    let key = ChaCha20Poly1305::new([1; 32]);
    let mut sealer = ChaCha20Poly1305Sealer::new(&key, &[0; 12], &[]).unwrap();
    // As far as the message so far takes the counter: ceil(len / 64)
    // blocks from 1.
    sealer.state.len = MAX_LEN - 65;
    sealer.state.counter = u32::MAX;
    let mut piece = [7u8; 66];
    assert_eq!(sealer.update(&mut piece), Err(Error::WrongLength));
    assert_eq!(piece, [7; 66]);
    sealer.update(&mut piece[..65]).unwrap();
    sealer.update(&mut []).unwrap();
    assert_eq!(sealer.update(&mut [0]), Err(Error::WrongLength));
}

/// [`crate::aead::Key`] wipes its whole value instead of dropping the
/// cipher in it, so no public key reaches this type's own wipe.
#[test]
#[expect(unsafe_code, reason = "reads the dropped key's bytes in place")]
fn drop_wipes_the_key() {
    let mut key = ManuallyDrop::new(ChaCha20Poly1305::new([0xa5; 32]));
    // SAFETY: dropped once, and the bytes it leaves in place are plain
    // integers, still owned by `key`.
    let wiped = unsafe {
        ManuallyDrop::drop(&mut key);
        (&raw const *key).cast::<[u8; 32]>().read()
    };
    assert_eq!(wiped, [0; 32]);
}
