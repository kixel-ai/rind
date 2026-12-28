// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

#[cfg(rind_backend = "aarch64")]
pub(crate) use super::aarch64::{
    bignum_add::bignum_add,
    bignum_bitsize::bignum_bitsize,
    bignum_coprime::bignum_coprime,
    bignum_copy_row_from_table_mux::bignum_copy_row_from_table,
    bignum_ctz::bignum_ctz,
    bignum_digitsize::bignum_digitsize,
    bignum_montredc::bignum_montredc,
    bignum_mul::bignum_mul,
    bignum_negmodinv::bignum_negmodinv,
    bignum_optsub::bignum_optsub,
    mont::{mont_mul, mont_sqr},
    rsa_vg,
    word_recip::word_recip,
};
#[cfg(rind_backend = "arm")]
pub(crate) use super::arm::mont::{mont_mul, mont_sqr};
#[cfg(rind_backend = "portable")]
pub(crate) use super::generic::limbs::mont::{mont_mul, mont_sqr};
#[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
pub(crate) use super::generic::rsa_vg;
#[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
pub(crate) use super::generic::{
    bignum::{
        bignum_add, bignum_bitsize, bignum_copy_row_from_table, bignum_ctz, bignum_digitsize,
        bignum_negmodinv, bignum_optsub, word_recip,
    },
    limbs::mont::{bignum_montredc, bignum_mul},
    limbs::safegcd::bignum_coprime,
};
pub(crate) use super::posint::{ModExp, PosInt, SecretPosInt, trim_leading_zeroes};
#[cfg(all(rind_backend = "x86_64", test))]
pub(crate) use super::x86_64::bignum_copy_row_from_table::bignum_copy_row_from_table;
#[cfg(rind_backend = "x86_64")]
pub(crate) use super::x86_64::{
    bignum_add::bignum_add,
    bignum_bitsize::bignum_bitsize,
    bignum_coprime::bignum_coprime,
    bignum_ctz::bignum_ctz,
    bignum_digitsize::bignum_digitsize,
    bignum_montredc::bignum_montredc,
    bignum_mul::bignum_mul,
    bignum_negmodinv::bignum_negmodinv,
    bignum_optsub::bignum_optsub,
    mont::{mont_mul, mont_sqr},
    mont_exp::mont_exp,
    rsa_ifma::{IfmaCrt, RsaIfma},
    rsa_vg,
    rsaz::Rsaz,
    word_recip::word_recip,
};
