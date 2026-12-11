// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! The build script's HMAC-SHA256, which writes the module's integrity
//! value, against rind's.

#[path = "../build/hmac.rs"]
mod hmac;

#[test]
fn matches_rind() {
    let data: Vec<u8> = (0..300u32).map(|i| (i * 7 + 3) as u8).collect();
    // Keys shorter than, equal to, and longer than the block; messages around
    // each padding boundary; and data fed in uneven pieces.
    for key_len in [0, 1, 32, 63, 64, 65, 200] {
        let key = &data[..key_len];
        let reference = rind::hmac::Key::new(&rind::hmac::HMAC_SHA256, key);
        for len in (0..=300)
            .filter(|len| len % 64 <= 2 || (54..=58).contains(&(len % 64)) || len % 17 == 0)
        {
            let message = &data[..len];
            let mut ours = hmac::HmacSha256::new(key);
            for piece in message.chunks(13) {
                ours.update(piece);
            }
            assert_eq!(
                ours.finish(),
                rind::hmac::sign(&reference, message).as_ref(),
                "key {key_len} bytes, message {len} bytes"
            );
        }
    }
}
