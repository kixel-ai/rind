// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::*;

#[test]
fn tag_length_must_fit_rfc9106() {
    let secret = Secret::new(b"password");
    let max = u32::MAX as usize;
    assert_eq!(secret.check_lengths(b"saltsalt", max), Ok(()));
    assert_eq!(
        secret.check_lengths(b"saltsalt", max + 1),
        Err(Error::WrongLength)
    );
}
