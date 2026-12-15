// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::*;

#[test]
fn debug_omits_coordinates() {
    let (_, point) = ed448_base_mul_keypair(&[7; 56]);
    assert_eq!(format!("{point:?}"), "TwistedPoint { .. }");
}
