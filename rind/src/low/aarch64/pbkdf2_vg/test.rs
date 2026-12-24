// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::*;
use crate::low::ct::into_secret;

#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_pbkdf2_vg() {
    // Only the stubbed routines run with the crypto extension and SHA3 denied.
    assert!(std::env::var_os("RIND_CT_BINSEC").is_some());
    crate::low::ct_binsec::checked(|| {
        let password = into_secret([1; 200]);
        let salt = into_secret([2; 16]);
        for hash in [Hash::Sha1, Hash::Sha256, Hash::Sha384, Hash::Sha512] {
            let mut out = [0; 100];
            Pbkdf2(hash).derive(&password, &salt, NonZeroU32::new(3).unwrap(), &mut out);
            core::hint::black_box(out);
        }
    });
}
