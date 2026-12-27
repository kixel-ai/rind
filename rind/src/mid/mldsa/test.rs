// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::*;

/// Exercise the short-lane path without searching for a seed that rejects
/// at least 25 of the first 280 candidates in a SHAKE lane.
#[test]
fn resample_short_lanes() {
    fn check<P: Params>() {
        let rho = [42; SEED_LEN];
        let mut matrix = alloc::vec![Poly::ZERO; P::K * P::L];
        expand_a::<P>(&rho, &mut matrix);

        for i in 1..P::K {
            let first = i * P::L;
            if first.is_multiple_of(8) {
                continue;
            }
            // Make every candidate in the carried lanes exceed Q. Each
            // entry must restart from its own seed, including mid-row.
            let mut buf = [[0xff; FIRST]; 8];
            let mut row = [Poly::ZERO; MAX_L];
            fill_row::<P>(&rho, first, &mut row, &mut buf);
            for j in 0..P::L {
                assert_eq!(row[j].0, matrix[first + j].0);
            }
        }
    }

    let _entry = Entry::new_public();
    check::<MlDsa44>();
    check::<MlDsa65>();
    check::<MlDsa87>();
}
