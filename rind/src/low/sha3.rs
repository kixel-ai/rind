// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

#[cfg(rind_backend = "aarch64")]
pub(crate) use super::aarch64::{
    sha3_keccak_f1600_mux::sha3_keccak_f1600, sha3_keccak_nof4_f1600::sha3_keccak_nof4_f1600,
    sha3_keccak4_f1600_mux::sha3_keccak4_f1600,
};
#[cfg(all(feature = "ml-dsa", not(rind_backend = "x86_64")))]
pub(crate) use super::generic::keccak8::keccak8_together;
#[cfg(not(rind_backend = "x86_64"))]
pub(crate) use super::generic::keccak8::sha3_keccak_nof8_f1600;
#[cfg(rind_backend = "portable")]
pub(crate) use super::portable::keccak::{
    sha3_keccak_f1600, sha3_keccak_nof4_f1600, sha3_keccak4_f1600,
};
#[cfg(all(rind_backend = "x86_64", feature = "ml-dsa"))]
pub(crate) use super::x86_64::sha3_keccak8_f1600::keccak8_together;
#[cfg(rind_backend = "x86_64")]
pub(crate) use super::x86_64::{
    sha3_keccak_f1600::sha3_keccak_f1600,
    sha3_keccak_nof4_f1600::sha3_keccak_nof4_f1600,
    sha3_keccak4_f1600_shim::sha3_keccak4_f1600,
    sha3_keccak8_f1600::{Interleaved, sha3_keccak_nof8_f1600},
};
