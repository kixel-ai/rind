// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use crate::__ctgrind::{RunningMode, get_vbits, running_on_valgrind};

use super::*;

/// The eta samplers' `Public!` marks leave every accepted value secret:
/// what they return is public, and what they write is not.
#[test]
fn eta_marks_spare_accepted_values() {
    if running_on_valgrind() != RunningMode::Valgrind {
        return;
    }

    fn check<const N: usize>(sample: impl Fn(&mut MldsaPoly, &[u8; N]) -> u64) {
        // Every byte value, so every nibble is met, and enough to reach the
        // scalar tail and to fall short of it.
        for step in [1usize, 0x10, 0x11, 0xff] {
            let buf = low::ct::into_secret(core::array::from_fn(|i| (i * step) as u8));
            let mut r = MldsaPoly::ZERO;
            // Memcheck fails the loop's bound if the count is not public.
            let n = sample(&mut r, &buf) as usize;
            for c in &r.0[..n] {
                let mut bits = [0u8; 4];
                get_vbits(core::ptr::from_ref(c).cast(), &mut bits).unwrap();
                assert_ne!(bits, [0; 4]);
            }
        }
    }

    check(|r, buf| {
        super::super::mldsa_rej_uniform_eta2_vartime::mldsa_rej_uniform_eta2_vartime(
            &mut r.0,
            buf,
            &super::super::mlkem::MLKEM_REJ_UNIFORM_TABLE,
        )
    });
    check(|r, buf| {
        super::super::mldsa_rej_uniform_eta4_vartime::mldsa_rej_uniform_eta4_vartime(
            &mut r.0,
            buf,
            &super::super::mlkem::MLKEM_REJ_UNIFORM_TABLE,
        )
    });
}
