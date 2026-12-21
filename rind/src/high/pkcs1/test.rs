// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::*;
use crate::high::hash::Sha256;
use crate::mid::rng::SliceRandomSource;

#[test]
fn pss_requires_space_for_hash_salt_separator_and_trailer() {
    let mut rng = SliceRandomSource(&[7; 32]);
    for len in [31, 32, 64, 65] {
        assert_eq!(
            encode_pss_sig::<Sha256>(&mut vec![0; len], len * 8 - 1, &mut rng, &[0; 32], 32),
            Err(KeyFormatError::RsaModulus.into())
        );
    }
    encode_pss_sig::<Sha256>(&mut [0; 66], 527, &mut rng, &[0; 32], 32).unwrap();
}

#[test]
fn padding_propagates_random_source_failure() {
    let mut rng = SliceRandomSource(&[7; 31]);
    assert_eq!(
        encode_pss_sig::<Sha256>(&mut [0; 66], 527, &mut rng, &[0; 32], 32),
        Err(Error::RngFailed)
    );
    assert_eq!(
        encode_oaep::<Sha256>(&mut [0; 66], &mut rng, b"", b""),
        Err(Error::RngFailed)
    );
}

#[test]
fn oaep_requires_room_for_plaintext() {
    let mut em = [0; 67];
    encode_oaep::<Sha256>(&mut em, &mut SliceRandomSource(&[7; 32]), b"x", b"").unwrap();
    assert_eq!(
        decode_oaep::<Sha256>(&mut em, b"", &mut []),
        Err(Error::WrongLength)
    );
}
