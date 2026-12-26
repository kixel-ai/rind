// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

#[cfg(feature = "ml-dsa")]
pub(crate) use super::generic::mldsa_poly::MldsaPoly;
#[cfg(all(
    feature = "ml-dsa",
    any(rind_backend = "arm", rind_backend = "portable")
))]
pub(crate) use super::generic::mldsa_poly::{
    mldsa_caddq, mldsa_chknorm, mldsa_decompose_32, mldsa_decompose_88, mldsa_intt, mldsa_ntt,
    mldsa_nttunpack, mldsa_pointwise, mldsa_pointwise_acc, mldsa_poly_use_hint_32,
    mldsa_poly_use_hint_88, mldsa_polyz_unpack_17, mldsa_polyz_unpack_19, mldsa_reduce,
    mldsa_rej_uniform_eta2_vartime, mldsa_rej_uniform_eta4_vartime, mldsa_rej_uniform_vartime,
};
pub(crate) use super::generic::mlkem::{MlkemMulCache, MlkemPoly};
#[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
pub(crate) use super::generic::{
    mlkem::{
        mlkem_compress_d4, mlkem_compress_d5, mlkem_compress_d10, mlkem_compress_d11,
        mlkem_frombytes, mlkem_unpack,
    },
    mlkem_poly::{
        mlkem_basemul_k2, mlkem_basemul_k3, mlkem_basemul_k4, mlkem_intt, mlkem_mulcache_compute,
        mlkem_ntt, mlkem_reduce, mlkem_rej_uniform_vartime, mlkem_tobytes, mlkem_tomont,
    },
};

cfg_if::cfg_if! {
    if #[cfg(rind_backend = "x86_64")] {
        #[cfg(feature = "ml-dsa")]
        pub(crate) use super::x86_64::mldsa::{
            mldsa_ntt, mldsa_intt, mldsa_nttunpack, mldsa_pointwise, mldsa_pointwise_acc,
            mldsa_reduce, mldsa_caddq, mldsa_chknorm, mldsa_decompose_32, mldsa_decompose_88,
            mldsa_poly_use_hint_32, mldsa_poly_use_hint_88, mldsa_polyz_unpack_17,
            mldsa_polyz_unpack_19, mldsa_rej_uniform_vartime, mldsa_rej_uniform_eta2_vartime,
            mldsa_rej_uniform_eta4_vartime,
        };
        pub(crate) use super::x86_64::mlkem768_vg;
        pub(crate) use super::x86_64::mlkem::{
            mlkem_ntt,
            mlkem_intt,
            mlkem_mulcache_compute,
            mlkem_rej_uniform_vartime,
            mlkem_basemul_k2,
            mlkem_basemul_k3,
            mlkem_basemul_k4,
            mlkem_reduce,
            mlkem_compress_d4,
            mlkem_compress_d5,
            mlkem_compress_d10,
            mlkem_compress_d11,
            mlkem_frombytes,
            mlkem_tobytes,
            mlkem_tomont,
            mlkem_unpack,
        };
    } else if #[cfg(rind_backend = "aarch64")] {
        #[cfg(feature = "ml-dsa")]
        pub(crate) use super::aarch64::mldsa::{
            mldsa_ntt, mldsa_intt, mldsa_nttunpack, mldsa_pointwise, mldsa_pointwise_acc,
            mldsa_reduce, mldsa_caddq, mldsa_chknorm, mldsa_decompose_32, mldsa_decompose_88,
            mldsa_poly_use_hint_32, mldsa_poly_use_hint_88, mldsa_polyz_unpack_17,
            mldsa_polyz_unpack_19, mldsa_rej_uniform_vartime, mldsa_rej_uniform_eta2_vartime,
            mldsa_rej_uniform_eta4_vartime,
        };
        pub(crate) use super::aarch64::mlkem768_vg;
        pub(crate) use super::aarch64::mlkem::{
            mlkem_ntt,
            mlkem_intt,
            mlkem_mulcache_compute,
            mlkem_rej_uniform_vartime,
        };
        pub(crate) use super::aarch64::mlkem_basemul_k2::mlkem_basemul_k2;
        pub(crate) use super::aarch64::mlkem_basemul_k3::mlkem_basemul_k3;
        pub(crate) use super::aarch64::mlkem_basemul_k4::mlkem_basemul_k4;
        pub(crate) use super::aarch64::mlkem_reduce::mlkem_reduce;
        pub(crate) use super::aarch64::mlkem_tobytes::mlkem_tobytes;
        pub(crate) use super::aarch64::mlkem_tomont::mlkem_tomont;
        pub(crate) use super::aarch64::mlkem::{mlkem_compress_d4, mlkem_compress_d5, mlkem_compress_d10, mlkem_compress_d11};
        pub(crate) use super::generic::mlkem::{mlkem_frombytes, mlkem_unpack};
    } else if #[cfg(rind_backend = "arm")] {
        pub(crate) use super::generic::mlkem768_vg;
    } else if #[cfg(rind_backend = "portable")] {
        pub(crate) use super::generic::mlkem768_vg;
    }
}
