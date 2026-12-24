// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::Unbounded;
use crate::low::{ct, generic::poly1305_32::Poly1305};

#[test]
fn stream_matches_26_bit_limbs_across_splits() {
    let mut key = core::array::from_fn(|i| (i as u8).wrapping_mul(37).wrapping_add(11));
    let mut message: Vec<u8> = (0..4096u32)
        .map(|i| (i.wrapping_mul(0x9e37_79b9) >> 23) as u8)
        .collect();
    ct::secret_slice(&mut key);
    ct::secret_slice(&mut message);

    for len in [0, 1, 15, 16, 17, 31, 32, 63, 64, 65, 1023, 1024, 1025, 4096] {
        let input = &message[..len];
        let mut reference = Poly1305::new(&key);
        reference.add_bytes(input);
        let expected = ct::into_public(reference.finish());

        for piece in [1, 7, 16, 31, 64, 127, 1024] {
            let mut stream = Unbounded::new(&key);
            for chunk in input.chunks(piece) {
                stream.add_bytes(chunk);
            }
            assert_eq!(
                ct::into_public(stream.finish()),
                expected,
                "{len} bytes in pieces of {piece}"
            );
        }
    }
}
