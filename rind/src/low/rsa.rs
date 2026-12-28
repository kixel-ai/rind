// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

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

cfg_if::cfg_if! {
    if #[cfg(rind_backend = "x86_64")] {
        pub(crate) use super::x86_64::bignum_add::bignum_add;
        pub(crate) use super::x86_64::bignum_bitsize::bignum_bitsize;
        pub(crate) use super::x86_64::bignum_coprime::bignum_coprime;
        #[cfg(test)]
        pub(crate) use super::x86_64::bignum_copy_row_from_table::bignum_copy_row_from_table;
        pub(crate) use super::x86_64::bignum_ctz::bignum_ctz;
        pub(crate) use super::x86_64::bignum_digitsize::bignum_digitsize;
        pub(crate) use super::x86_64::bignum_montredc::bignum_montredc;
        pub(crate) use super::x86_64::bignum_mul::bignum_mul;
        pub(crate) use super::x86_64::bignum_negmodinv::bignum_negmodinv;
        pub(crate) use super::x86_64::bignum_optsub::bignum_optsub;
        pub(crate) use super::x86_64::word_recip::word_recip;
        pub(crate) use super::x86_64::rsa_vg;
        pub(crate) use super::x86_64::mont::{mont_mul, mont_sqr};
        pub(crate) use super::x86_64::mont_exp::mont_exp;
        pub(crate) use super::x86_64::rsaz::Rsaz;
        pub(crate) use super::x86_64::rsa_ifma::{IfmaCrt, RsaIfma};
    } else if #[cfg(rind_backend = "aarch64")] {
        pub(crate) use super::aarch64::bignum_add::bignum_add;
        pub(crate) use super::aarch64::bignum_bitsize::bignum_bitsize;
        pub(crate) use super::aarch64::bignum_coprime::bignum_coprime;
        pub(crate) use super::aarch64::bignum_copy_row_from_table_mux::bignum_copy_row_from_table;
        pub(crate) use super::aarch64::bignum_ctz::bignum_ctz;
        pub(crate) use super::aarch64::bignum_digitsize::bignum_digitsize;
        pub(crate) use super::aarch64::bignum_montredc::bignum_montredc;
        pub(crate) use super::aarch64::bignum_mul::bignum_mul;
        pub(crate) use super::aarch64::bignum_negmodinv::bignum_negmodinv;
        pub(crate) use super::aarch64::bignum_optsub::bignum_optsub;
        pub(crate) use super::aarch64::word_recip::word_recip;
        pub(crate) use super::aarch64::rsa_vg;
        pub(crate) use super::aarch64::mont::{mont_mul, mont_sqr};
    } else if #[cfg(rind_backend = "arm")] {
        pub(crate) use super::arm::mont::{mont_mul, mont_sqr};
        pub(crate) use super::generic::rsa_vg;
    } else if #[cfg(rind_backend = "portable")] {
        pub(crate) use super::generic::limbs::mont::{mont_mul, mont_sqr};
        pub(crate) use super::generic::rsa_vg;
    }
}
