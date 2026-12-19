// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::*;

#[test]
fn debug_omits_coordinates() {
    let (_, point) = ed448_base_mul_keypair(&[7; 56]);
    assert_eq!(format!("{point:?}"), "TwistedPoint { .. }");
}

#[test]
fn sign_byte_is_canonical_parity() {
    let mut p = [0xff; 56];
    p[28] = 0xfe;
    let mut p_minus_1 = p;
    p_minus_1[0] = 0xfe;
    let mut p_plus_1 = [0xff; 56];
    p_plus_1[..28].fill(0);
    for (x, expected) in [
        (Field::ZERO, 0),
        (Field::ONE, 0x80),
        (Field::small(2), 0),
        (Field::decode(&p_minus_1), 0),
        (Field::decode(&p), 0),
        (Field::decode(&p_plus_1), 0x80),
    ] {
        let x = ct::into_secret(x);
        assert_eq!(ct::into_public(sign_byte(&x)), expected);
    }
}
