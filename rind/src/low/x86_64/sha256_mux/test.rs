// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::{Path, path};

// `cpu.rs`'s test of this name checks the features. This one checks the
// routine, since CPUs with SSSE3 or AVX but not AVX2 run the scalar one too.
#[test]
fn detects_the_expected_cpu() {
    if let Some(expected) = std::env::var_os("RIND_TEST_X86_SHA256_NOHW") {
        assert_eq!(matches!(path(), Path::Nohw), expected == "1");
    }
}
