// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

#[cfg(rind_backend = "aarch64")]
pub(crate) use super::aarch64::{
    bignum_cmp_lt::bignum_cmp_lt, bignum_demont::bignum_demont, bignum_eq::bignum_eq,
    bignum_modadd::bignum_modadd, bignum_modinv::bignum_modinv, bignum_modsub::bignum_modsub,
    bignum_montifier::bignum_montifier, bignum_montmul::bignum_montmul, bignum_mux::bignum_mux,
};
#[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
pub(crate) use super::generic::{
    bignum::{bignum_cmp_lt, bignum_modsub},
    limbs::mont::bignum_montifier,
    limbs::p384::bignum_mux,
    // libcrux's P-256 runs 64-bit limbs and recomputes the nonce's point to
    // sign, it exports P-384 only as ECDH, and it has no P-521, so rind
    // composes their arithmetic itself.
    order::{bignum_demont, bignum_modadd, bignum_modinv, bignum_montmul},
};
#[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
pub(crate) use super::portable::bignum_eq::bignum_eq;
#[cfg(rind_backend = "x86_64")]
pub(crate) use super::x86_64::{
    bignum_cmp_lt::bignum_cmp_lt, bignum_demont::bignum_demont, bignum_eq::bignum_eq,
    bignum_modadd::bignum_modadd, bignum_modinv::bignum_modinv, bignum_modsub::bignum_modsub,
    bignum_montifier::bignum_montifier, bignum_montmul::bignum_montmul, bignum_mux::bignum_mux,
};
