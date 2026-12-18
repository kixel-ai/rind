// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! The operations `proof` exports, against RustCrypto's SHA-3, which shares no
//! code with rind's, through each way the digest API reaches them.

use proptest::collection::vec;
use proptest::prelude::*;
use rind::digest::{self, Algorithm, Context, SHA3_256, SHA3_384, SHA3_512};
use sha3::Digest as _;

type Independent = fn(&[u8]) -> Vec<u8>;

fn sha3s() -> [(&'static Algorithm, Independent); 3] {
    [
        (&SHA3_256, |m| sha3::Sha3_256::digest(m).to_vec()),
        (&SHA3_384, |m| sha3::Sha3_384::digest(m).to_vec()),
        (&SHA3_512, |m| sha3::Sha3_512::digest(m).to_vec()),
    ]
}

proptest! {
    // Up to 600 bytes spans several blocks of every rate (72 to 136 bytes).
    #[test]
    fn sha3_matches(
        message in vec(any::<u8>(), 0..600),
        splits in vec(any::<prop::sample::Index>(), 0..4),
    ) {
        let mut splits: Vec<_> = splits.iter().map(|s| s.index(message.len() + 1)).collect();
        splits.sort();
        for (algorithm, independent) in sha3s() {
            let expected = independent(&message);
            prop_assert_eq!(algorithm.output_len(), expected.len());
            let one_shot = digest::digest(algorithm, &message);
            prop_assert_eq!(one_shot.as_ref(), &expected[..]);

            let mut ctx = Context::new(algorithm);
            let mut start = 0;
            for &end in splits.iter().chain([&message.len()]) {
                ctx.update(&message[start..end]);
                start = end;
            }
            let fork = ctx.clone();
            let reset = ctx.finish_reset();
            prop_assert_eq!(reset.as_ref(), &expected[..]);
            let forked = fork.finish();
            prop_assert_eq!(forked.as_ref(), &expected[..]);
            // After a reset, the context hashes a new message from the start.
            ctx.update(&message);
            let again = ctx.finish();
            prop_assert_eq!(again.as_ref(), &expected[..]);
        }
    }
}
