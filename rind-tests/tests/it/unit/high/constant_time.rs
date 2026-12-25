// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use rind::{Error, constant_time::verify};

use crate::unit::ct;

// Under `admin/ctgrind`, memcheck fails this if the comparison branches on
// or indexes by either slice's contents.
#[cfg_attr(not(target_os = "none"), test)]
pub(crate) fn contents_stay_secret() {
    for len in [0, 1, 16, 32, 64, 255] {
        let mut a = vec![0x5a; len];
        ct::secret_slice(&mut a);

        let mut b = vec![0x5a; len];
        ct::secret_slice(&mut b);
        assert_eq!(verify(&a, &b), Ok(()));

        for i in 0..len {
            let mut b = vec![0x5a; len];
            b[i] = 0xa5;
            ct::secret_slice(&mut b);
            assert_eq!(verify(&a, &b), Err(Error::NotEqual));
        }
    }
}

#[test]
fn unequal_lengths() {
    assert_eq!(verify(&[], &[0]), Err(Error::WrongLength));
    assert_eq!(verify(&[0; 32], &[0; 31]), Err(Error::WrongLength));
    // A prefix of the other is still refused.
    assert_eq!(verify(b"tag", b"tag\0"), Err(Error::WrongLength));
}
