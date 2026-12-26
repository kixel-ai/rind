// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

#[cfg(feature = "slh-dsa")]
pub(crate) use super::generic::keccak4x::{
    sha3_keccak4x_shake256, sha3_keccak8x_available, sha3_keccak8x_shake256,
};

cfg_if::cfg_if! {
    if #[cfg(rind_backend = "x86_64")] {
        pub(crate) use super::x86_64::sha3_keccak_f1600::sha3_keccak_f1600;
        pub(crate) use super::x86_64::sha3_keccak4_f1600_shim::sha3_keccak4_f1600;
        pub(crate) use super::x86_64::sha3_keccak_nof4_f1600::sha3_keccak_nof4_f1600;
        pub(crate) use super::x86_64::sha3_keccak8_f1600::sha3_keccak_nof8_f1600;
        #[cfg(feature = "ml-dsa")]
        pub(crate) use super::x86_64::sha3_keccak8_f1600::keccak8_together;
    } else if #[cfg(rind_backend = "aarch64")] {
        pub(crate) use super::aarch64::sha3_keccak_f1600_mux::sha3_keccak_f1600;
        pub(crate) use super::aarch64::sha3_keccak4_f1600_mux::sha3_keccak4_f1600;
        pub(crate) use super::aarch64::sha3_keccak_nof4_f1600::sha3_keccak_nof4_f1600;
        pub(crate) use super::generic::keccak8::sha3_keccak_nof8_f1600;
        #[cfg(feature = "ml-dsa")]
        pub(crate) use super::generic::keccak8::keccak8_together;
    } else if #[cfg(rind_backend = "arm")] {
        // SHA-1, SHA-256, and SHA-512 are aws-lc's assembly: SHA-1 and SHA-256
        // on the crypto extension where present, else NEON or scalar.
        pub(crate) use super::arm::keccak1600_armv4::{
            sha3_keccak4_f1600, sha3_keccak_f1600, sha3_keccak_nof4_f1600,
        };
        pub(crate) use super::generic::keccak8::sha3_keccak_nof8_f1600;
        #[cfg(feature = "ml-dsa")]
        pub(crate) use super::generic::keccak8::keccak8_together;
    } else if #[cfg(rind_backend = "portable")] {
        pub(crate) use super::portable::keccak::{
            sha3_keccak4_f1600, sha3_keccak_f1600, sha3_keccak_nof4_f1600,
        };
        pub(crate) use super::generic::keccak8::sha3_keccak_nof8_f1600;
        #[cfg(feature = "ml-dsa")]
        pub(crate) use super::generic::keccak8::keccak8_together;
    }
}
