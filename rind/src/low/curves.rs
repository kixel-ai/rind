// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

pub(crate) use super::generic::naf::public_naf;
#[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
pub(crate) use super::generic::{
    limbs::p256::{
        bignum_add_p256, bignum_demont_p256, bignum_inv_p256, bignum_mod_n256, bignum_montmul_p256,
        bignum_montsqr_p256, bignum_neg_p256, bignum_tomont_p256, p256_montjadd, p256_montjdouble,
        p256_montjmixadd, p256_montjscalarmul, p256_scalarmulbase,
    },
    limbs::p384::{
        bignum_add_p384, bignum_aff_point_select_p384, bignum_demont_p384, bignum_inv_p384,
        bignum_jac_point_select_p384, bignum_mod_n384, bignum_montmul_p384, bignum_montsqr_p384,
        bignum_neg_p384, bignum_tomont_p384, p384_montjadd, p384_montjdouble, p384_montjmixadd,
    },
    limbs::p521::{
        PublicSum as P521PublicSum, bignum_add_p521, bignum_aff_point_select_p521, bignum_inv_p521,
        bignum_mod_n521, bignum_mul_p521, bignum_neg_p521, bignum_sqr_p521, p521_jadd,
        p521_jdouble, p521_jmixadd, p521_jscalarmul,
    },
};
#[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
pub(crate) use super::portable::curve25519::{
    bignum_madd_n25519, bignum_mod_n25519, bignum_mul_p25519, bignum_neg_p25519,
    curve25519_x25519base, edwards25519_decode, edwards25519_msm, edwards25519_scalarmulbase,
};

cfg_if::cfg_if! {
    if #[cfg(rind_backend = "x86_64")] {
        pub(crate) use super::x86_64::bignum_add_p256::bignum_add_p256;
        pub(crate) use super::x86_64::bignum_add_p384::bignum_add_p384;
        pub(crate) use super::x86_64::bignum_add_p521::bignum_add_p521;
        pub(crate) use super::x86_64::bignum_point_select::{
            bignum_aff_point_select_p256, bignum_aff_point_select_p384, bignum_aff_point_select_p521,
        };
        pub(crate) use super::x86_64::adx_mux::bignum_demont_p256;
        pub(crate) use super::x86_64::adx_mux::bignum_demont_p384;
        pub(crate) use super::x86_64::bignum_inv_p256::bignum_inv_p256;
        pub(crate) use super::x86_64::bignum_inv_p384::bignum_inv_p384;
        pub(crate) use super::x86_64::bignum_inv_p521::bignum_inv_p521;
        pub(crate) use super::x86_64::adx_mux::bignum_madd_n25519;
        pub(crate) use super::x86_64::bignum_mod_n25519::bignum_mod_n25519;
        pub(crate) use super::x86_64::bignum_mod_n256::bignum_mod_n256;
        pub(crate) use super::x86_64::bignum_mod_n384::bignum_mod_n384;
        pub(crate) use super::x86_64::adx_mux::bignum_mod_n521;
        pub(crate) use super::x86_64::adx_mux::bignum_montmul_p256;
        pub(crate) use super::x86_64::adx_mux::bignum_montmul_p384;
        pub(crate) use super::x86_64::adx_mux::bignum_montsqr_p256;
        pub(crate) use super::x86_64::adx_mux::bignum_montsqr_p384;
        pub(crate) use super::x86_64::adx_mux::bignum_mul_p25519;
        pub(crate) use super::x86_64::adx_mux::bignum_mul_p521;
        pub(crate) use super::x86_64::bignum_neg_p25519::bignum_neg_p25519;
        pub(crate) use super::x86_64::bignum_neg_p256::bignum_neg_p256;
        pub(crate) use super::x86_64::bignum_neg_p384::bignum_neg_p384;
        pub(crate) use super::x86_64::bignum_neg_p521::bignum_neg_p521;
        pub(crate) use super::x86_64::adx_mux::bignum_sqr_p521;
        pub(crate) use super::x86_64::adx_mux::bignum_tomont_p256;
        pub(crate) use super::x86_64::adx_mux::bignum_tomont_p384;
        pub(crate) use super::x86_64::adx_mux::curve25519_x25519;
        pub(crate) use super::x86_64::adx_mux::curve25519_x25519base;
        pub(crate) use super::x86_64::curve25519_avx_ifma::Curve25519AvxIfma;
        pub(crate) use super::x86_64::curve25519_ifma::Curve25519Ifma;
        pub(crate) use super::x86_64::adx_mux::edwards25519_decode;
        pub(crate) use super::x86_64::adx_mux::edwards25519_epadd;
        pub(crate) use super::x86_64::adx_mux::edwards25519_epdouble;
        pub(crate) use super::x86_64::adx_mux::edwards25519_pdouble;
        pub(crate) use super::x86_64::adx_mux::edwards25519_scalarmulbase;
        pub(crate) use super::x86_64::adx_mux::edwards25519_msm;
        pub(crate) use super::x86_64::p256_vg;
        pub(crate) use super::x86_64::p384_vg;
        pub(crate) use super::x86_64::adx_mux::p256_montjadd;
        pub(crate) use super::x86_64::adx_mux::p256_montjdouble;
        pub(crate) use super::x86_64::adx_mux::p256_montjmixadd;
        pub(crate) use super::x86_64::adx_mux::p256_scalarmul;
        pub(crate) use super::x86_64::ecp_nistz256::p256_point_add_affine;
        pub(crate) use super::x86_64::adx_mux::p384_montjadd;
        pub(crate) use super::x86_64::adx_mux::p384_montjmixadd;
        pub(crate) use super::x86_64::adx_mux::p384_montjdouble;
        pub(crate) use super::x86_64::adx_mux::p384_montjscalarmul;
        pub(crate) use super::x86_64::adx_mux::p521_jadd;
        pub(crate) use super::x86_64::adx_mux::p521_jdouble;
        pub(crate) use super::x86_64::adx_mux::p521_jmixadd;
        pub(crate) use super::x86_64::adx_mux::p521_jscalarmul;
    } else if #[cfg(rind_backend = "aarch64")] {
        pub(crate) use super::aarch64::bignum_add_p256::bignum_add_p256;
        pub(crate) use super::aarch64::bignum_add_p384::bignum_add_p384;
        pub(crate) use super::aarch64::bignum_add_p521::bignum_add_p521;
        pub(crate) use super::aarch64::bignum_point_select::{bignum_aff_point_select_p384, bignum_aff_point_select_p521};
        pub(crate) use super::aarch64::bignum_demont_p256::bignum_demont_p256;
        pub(crate) use super::aarch64::bignum_demont_p384::bignum_demont_p384;
        pub(crate) use super::aarch64::bignum_inv_p256::bignum_inv_p256;
        pub(crate) use super::aarch64::bignum_inv_p384::bignum_inv_p384;
        pub(crate) use super::aarch64::bignum_inv_p521::bignum_inv_p521;
        pub(crate) use super::aarch64::bignum_madd_n25519::bignum_madd_n25519;
        pub(crate) use super::aarch64::bignum_mod_n25519::bignum_mod_n25519;
        pub(crate) use super::aarch64::bignum_mod_n256::bignum_mod_n256;
        pub(crate) use super::aarch64::bignum_mod_n384::bignum_mod_n384;
        pub(crate) use super::aarch64::bignum_mod_n521::bignum_mod_n521;
        pub(crate) use super::aarch64::bignum_montmul_p256::bignum_montmul_p256;
        pub(crate) use super::aarch64::bignum_montmul_p384::bignum_montmul_p384;
        pub(crate) use super::aarch64::bignum_montsqr_p256::bignum_montsqr_p256;
        pub(crate) use super::aarch64::bignum_montsqr_p384::bignum_montsqr_p384;
        pub(crate) use super::aarch64::bignum_mul_p25519::bignum_mul_p25519;
        pub(crate) use super::aarch64::bignum_mul_p521::bignum_mul_p521;
        pub(crate) use super::aarch64::bignum_neg_p25519::bignum_neg_p25519;
        pub(crate) use super::aarch64::bignum_neg_p256::bignum_neg_p256;
        pub(crate) use super::aarch64::bignum_neg_p384::bignum_neg_p384;
        pub(crate) use super::aarch64::bignum_neg_p521::bignum_neg_p521;
        pub(crate) use super::aarch64::bignum_sqr_p521::bignum_sqr_p521;
        pub(crate) use super::aarch64::bignum_tomont_p256::bignum_tomont_p256;
        pub(crate) use super::aarch64::bignum_tomont_p384::bignum_tomont_p384;
        pub(crate) use super::aarch64::curve25519_x25519::curve25519_x25519;
        pub(crate) use super::aarch64::curve25519_x25519base::curve25519_x25519base;
        pub(crate) use super::aarch64::curve25519_avx_ifma::Curve25519AvxIfma;
        pub(crate) use super::aarch64::curve25519_ifma::Curve25519Ifma;
        pub(crate) use super::aarch64::edwards25519_decode::edwards25519_decode;
        pub(crate) use super::aarch64::edwards25519_epadd::edwards25519_epadd;
        pub(crate) use super::aarch64::edwards25519_epdouble::edwards25519_epdouble;
        pub(crate) use super::aarch64::edwards25519_pdouble::edwards25519_pdouble;
        pub(crate) use super::aarch64::edwards25519_scalarmulbase::edwards25519_scalarmulbase;
        pub(crate) use super::generic::edwards25519_msm::edwards25519_msm;
        pub(crate) use super::aarch64::p256_vg;
        pub(crate) use super::aarch64::p384_vg;
        pub(crate) use super::aarch64::p256_montjadd::p256_montjadd;
        pub(crate) use super::aarch64::p256_montjdouble::p256_montjdouble;
        pub(crate) use super::aarch64::p256_montjmixadd::p256_montjmixadd;
        pub(crate) use super::aarch64::p256_scalarmul::p256_scalarmul;
        pub(crate) use super::aarch64::p256_scalarmulbase::p256_scalarmulbase;
        pub(crate) use super::aarch64::p384_montjadd::p384_montjadd;
        pub(crate) use super::aarch64::p384_montjmixadd::p384_montjmixadd;
        pub(crate) use super::aarch64::p384_montjdouble::p384_montjdouble;
        pub(crate) use super::aarch64::p384_montjscalarmul::p384_montjscalarmul;
        pub(crate) use super::aarch64::p521_jadd::p521_jadd;
        pub(crate) use super::aarch64::p521_jdouble::p521_jdouble;
        pub(crate) use super::aarch64::p521_jmixadd::p521_jmixadd;
        pub(crate) use super::aarch64::p521_jscalarmul::p521_jscalarmul;
    } else if #[cfg(rind_backend = "arm")] {
        pub(crate) use super::arm::curve25519::curve25519_x25519;
        pub(crate) use super::generic::p256_vg;
        pub(crate) use super::generic::p384_vg;
    } else if #[cfg(rind_backend = "portable")] {
        pub(crate) use super::portable::curve25519::curve25519_x25519;
        pub(crate) use super::generic::p256_vg;
        pub(crate) use super::generic::p384_vg;
    }
}
