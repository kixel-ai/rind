// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use crate::Error;
use crate::low::{Entry, ct, ct_equal};

/// Checks in constant time that `a` and `b` hold the same bytes.
///
/// Their lengths are public: unequal ones fail with [`Error::WrongLength`]
/// before either is read. Unequal contents fail with [`Error::NotEqual`],
/// after reading every byte of both.
pub fn verify(a: &[u8], b: &[u8]) -> Result<(), Error> {
    let _entry = Entry::new_secret();
    if a.len() != b.len() {
        return Err(Error::WrongLength);
    }
    match ct::into_public(ct_equal(a, b)) {
        true => Ok(()),
        false => Err(Error::NotEqual),
    }
}
