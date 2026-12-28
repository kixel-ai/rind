// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

#[cfg(rind_backend = "aarch64")]
pub(crate) use super::aarch64::{
    bignum_add_p256::bignum_add_p256,
    bignum_add_p384::bignum_add_p384,
    bignum_add_p521::bignum_add_p521,
    bignum_demont_p256::bignum_demont_p256,
    bignum_demont_p384::bignum_demont_p384,
    bignum_inv_p256::bignum_inv_p256,
    bignum_inv_p384::bignum_inv_p384,
    bignum_inv_p521::bignum_inv_p521,
    bignum_madd_n25519::bignum_madd_n25519,
    bignum_mod_n256::bignum_mod_n256,
    bignum_mod_n384::bignum_mod_n384,
    bignum_mod_n521::bignum_mod_n521,
    bignum_mod_n25519::bignum_mod_n25519,
    bignum_montmul_p256::bignum_montmul_p256,
    bignum_montmul_p384::bignum_montmul_p384,
    bignum_montsqr_p256::bignum_montsqr_p256,
    bignum_montsqr_p384::bignum_montsqr_p384,
    bignum_mul_p521::bignum_mul_p521,
    bignum_mul_p25519::bignum_mul_p25519,
    bignum_neg_p256::bignum_neg_p256,
    bignum_neg_p384::bignum_neg_p384,
    bignum_neg_p521::bignum_neg_p521,
    bignum_neg_p25519::bignum_neg_p25519,
    bignum_point_select::{bignum_aff_point_select_p384, bignum_aff_point_select_p521},
    bignum_sqr_p521::bignum_sqr_p521,
    bignum_tomont_p256::bignum_tomont_p256,
    bignum_tomont_p384::bignum_tomont_p384,
    curve25519_avx_ifma::Curve25519AvxIfma,
    curve25519_ifma::Curve25519Ifma,
    curve25519_x25519::curve25519_x25519,
    curve25519_x25519base::curve25519_x25519base,
    edwards25519_decode::edwards25519_decode,
    edwards25519_epadd::edwards25519_epadd,
    edwards25519_epdouble::edwards25519_epdouble,
    edwards25519_pdouble::edwards25519_pdouble,
    edwards25519_scalarmulbase::edwards25519_scalarmulbase,
    p256_montjadd::p256_montjadd,
    p256_montjdouble::p256_montjdouble,
    p256_montjmixadd::p256_montjmixadd,
    p256_scalarmul::p256_scalarmul,
    p256_scalarmulbase::p256_scalarmulbase,
    p256_vg,
    p384_montjadd::p384_montjadd,
    p384_montjdouble::p384_montjdouble,
    p384_montjmixadd::p384_montjmixadd,
    p384_montjscalarmul::p384_montjscalarmul,
    p384_vg,
    p521_jadd::p521_jadd,
    p521_jdouble::p521_jdouble,
    p521_jmixadd::p521_jmixadd,
    p521_jscalarmul::p521_jscalarmul,
};
#[cfg(rind_backend = "arm")]
pub(crate) use super::arm::curve25519::curve25519_x25519;
#[cfg(rind_backend = "aarch64")]
pub(crate) use super::generic::edwards25519_msm::edwards25519_msm;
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
pub(crate) use super::generic::{p256_vg, p384_vg};
#[cfg(rind_backend = "portable")]
pub(crate) use super::portable::curve25519::curve25519_x25519;
#[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
pub(crate) use super::portable::curve25519::{
    bignum_madd_n25519, bignum_mod_n25519, bignum_mul_p25519, bignum_neg_p25519,
    curve25519_x25519base, edwards25519_decode, edwards25519_msm, edwards25519_scalarmulbase,
};
#[cfg(rind_backend = "x86_64")]
pub(crate) use super::x86_64::{
    adx_mux::{
        bignum_demont_p256, bignum_demont_p384, bignum_madd_n25519, bignum_mod_n521,
        bignum_montmul_p256, bignum_montmul_p384, bignum_montsqr_p256, bignum_montsqr_p384,
        bignum_mul_p521, bignum_mul_p25519, bignum_sqr_p521, bignum_tomont_p256,
        bignum_tomont_p384, curve25519_x25519, curve25519_x25519base, edwards25519_decode,
        edwards25519_epadd, edwards25519_epdouble, edwards25519_msm, edwards25519_pdouble,
        edwards25519_scalarmulbase, p256_montjadd, p256_montjdouble, p256_montjmixadd,
        p256_scalarmul, p384_montjadd, p384_montjdouble, p384_montjmixadd, p384_montjscalarmul,
        p521_jadd, p521_jdouble, p521_jmixadd, p521_jscalarmul,
    },
    bignum_add_p256::bignum_add_p256,
    bignum_add_p384::bignum_add_p384,
    bignum_add_p521::bignum_add_p521,
    bignum_inv_p256::bignum_inv_p256,
    bignum_inv_p384::bignum_inv_p384,
    bignum_inv_p521::bignum_inv_p521,
    bignum_mod_n256::bignum_mod_n256,
    bignum_mod_n384::bignum_mod_n384,
    bignum_mod_n25519::bignum_mod_n25519,
    bignum_neg_p256::bignum_neg_p256,
    bignum_neg_p384::bignum_neg_p384,
    bignum_neg_p521::bignum_neg_p521,
    bignum_neg_p25519::bignum_neg_p25519,
    bignum_point_select::{
        bignum_aff_point_select_p256, bignum_aff_point_select_p384, bignum_aff_point_select_p521,
    },
    curve25519_avx_ifma::Curve25519AvxIfma,
    curve25519_ifma::Curve25519Ifma,
    ecp_nistz256::p256_point_add_affine,
    p256_vg, p384_vg,
};
