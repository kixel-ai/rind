// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::{Poly1305, Unbounded};
use crate::low::ct;
use crate::test::file_test;

#[test]
fn aws_lc_vectors_across_splits() {
    for test in file_test::tests("aws-lc/crypto/poly1305/poly1305_tests.txt") {
        let key: [u8; 32] = test.bytes("Key").try_into().unwrap();
        let input = test.bytes("Input");
        let expected = test.bytes("MAC");

        let mut p = Unbounded::new(&key);
        p.add_bytes(&input);
        assert_eq!(p.finish(), &expected[..], "one-shot {test}");

        let (head, tail) = input.split_at(input.len() / 3);
        let mut p = Unbounded::new(&key);
        p.add_bytes(head);
        p.add_bytes(tail);
        assert_eq!(p.finish(), &expected[..], "split {test}");
    }
}

#[test]
fn all_ff_modulus_edges() {
    let mut key = [0xff; 32];
    let mut message = vec![0xff; 4113];
    ct::secret_slice(&mut key);
    ct::secret_slice(&mut message);

    for len in [0, 1, 15, 16, 17, 31, 63, 1023, 1024, 1025, 1088, 1152, 4113] {
        let input = &message[..len];
        let mut scalar = Poly1305::new(&key);
        scalar.add_bytes(input);
        let expected = ct::into_public(scalar.finish());

        for piece in [1, 7, 15, 16, 63, 256, 1023, 1024, 1088] {
            let mut assembly = Unbounded::new(&key);
            for chunk in input.chunks(piece) {
                assembly.add_bytes(chunk);
            }
            assert_eq!(
                ct::into_public(assembly.finish()),
                expected,
                "{len} bytes in pieces of {piece}"
            );
        }
    }
}

#[test]
fn assembly_matches_scalar_across_splits() {
    let mut key = core::array::from_fn(|i| (i as u8).wrapping_mul(37).wrapping_add(11));
    let mut message: Vec<u8> = (0..4096u32)
        .map(|i| (i.wrapping_mul(0x9e37_79b9) >> 23) as u8)
        .collect();
    ct::secret_slice(&mut key);
    ct::secret_slice(&mut message);

    for len in [0, 1, 15, 16, 17, 31, 32, 63, 64, 65, 1023, 1024, 1025, 4096] {
        let input = &message[..len];
        let mut scalar = Poly1305::new(&key);
        scalar.add_bytes(input);
        let expected = ct::into_public(scalar.finish());

        for piece in [1, 7, 16, 31, 64, 127, 1024] {
            let mut assembly = Unbounded::new(&key);
            for chunk in input.chunks(piece) {
                assembly.add_bytes(chunk);
            }
            assert_eq!(
                ct::into_public(assembly.finish()),
                expected,
                "{len} bytes in pieces of {piece}"
            );
        }
    }
}
