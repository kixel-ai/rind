// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! P-384 on pyca/verified-garbage's proven routines (`super::vg`): `d·G`,
//! which key generation and ECDSA signing take, and ECDSA verification.
//! Both use VG's AVX2 variant with BMI2 and ADX. Other CPUs take VG's
//! baseline for `d·G` and rind's own verification routine.
//! Keep both wrappers out of line so `admin/ct-vartime` can check that
//! `Mcdt` covers the AVX2 routines' `vpmuludq` instructions in every caller.

use super::cpu::HaveAdxForVg;
use super::curve25519_ifma::Scratch;
use super::vg;

/// Proof that VG's `d·G` runs here, as it does on every x86_64 CPU, and
/// whether the CPU has its AVX2, BMI2 and ADX variant's features.
#[derive(Clone, Copy, Debug)]
pub(crate) struct MulBase(Option<HaveAdxForVg>);

impl MulBase {
    pub(crate) fn check() -> Option<Self> {
        Some(Self(HaveAdxForVg::check()))
    }

    /// `d·G` in X9.62's uncompressed encoding, in constant time, for `d`
    /// (big endian) in [1, n); `None` for any other `d`.
    #[inline(never)]
    pub(crate) fn public_key(self, d: &[u8; 48]) -> Option<[u8; 97]> {
        use vg::{vg_ec_p384_public_key::*, vg_ec_p384_public_key_avx2::*};
        let mut out = [0u8; 97];
        let mut scratch = Scratch::<1024>::new();
        let (o, s) = (&mut out, scratch.as_mut_ptr());
        // SAFETY: every pointer is to a distinct Rust object valid for its
        // size, so none overlaps another, the stack, or the end of the
        // address space. `self.0` proves the CPU has the AVX2 variant's
        // features.
        let ok = unsafe {
            match self.0 {
                Some(_) => {
                    let _mcdt = crate::low::Mcdt::enter();
                    asm_call!(unsafe extern "sysv64" vg_ec_p384_public_key_avx2(o, d, s))
                }
                None => asm_call!(unsafe extern "sysv64" vg_ec_p384_public_key(o, d, s)),
            }
        };
        // Whether `d` is in range is public: rind's keys and nonces always
        // are.
        (crate::low::ct::into_public(ok) == 1).then_some(out)
    }
}

/// Proof that VG's ECDSA verification runs here: the CPU has AVX2, BMI2 and ADX.
/// Without them, VG's baseline routine measured slower than rind's on AMD's
/// cores, so rind's runs instead.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Verify(HaveAdxForVg);

impl Verify {
    pub(crate) fn check() -> Option<Self> {
        HaveAdxForVg::check().map(Self)
    }

    /// FIPS 186-5's ECDSA verification (section 6.4.2) of the signature
    /// `sig`, `r` then `s` big endian, of the message representative `e`, big
    /// endian, under the X9.62 uncompressed key `public`. False for a key off
    /// the curve or a coordinate not below p, and for `r` or `s` outside
    /// [1, n).
    #[inline(never)]
    pub(crate) fn ecdsa_verify(self, public: &[u8; 97], e: &[u8; 48], sig: &[u8; 96]) -> bool {
        let mut scratch = Scratch::<1024>::new();
        let (e, len, s) = (e.as_ptr(), e.len(), scratch.as_mut_ptr());
        let _mcdt = crate::low::Mcdt::enter();
        // SAFETY: every pointer is to a distinct Rust object valid for its
        // size, `e` for `len` bytes, so none overlaps another, the stack, or
        // the end of the address space. `self` proves the CPU has AVX2,
        // BMI2 and ADX.
        let ok = unsafe {
            asm_call!(unsafe extern "sysv64" (vg::vg_ecdsa_p384_verify_avx2::vg_ecdsa_p384_verify_avx2)(public, e, len, sig, s))
        };
        ok == 1
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;

    #[test]
    #[ignore = "admin/ct-binsec runs it under BINSEC"]
    fn ct_binsec_p384_base() {
        crate::low::ct_binsec::checked(|| {
            MulBase(None).public_key(&crate::low::ct::into_secret([1; 48]))
        });
    }

    // The CPU picks one variant, so each runs here: the baseline one always,
    // and the AVX2 one where the CPU has it, on a secret scalar each, which
    // `admin/ctgrind` checks they handle in constant time.
    #[test]
    fn variants_agree() {
        let d = crate::low::ct::into_secret([0x5a; 48]);
        let base = crate::low::ct::into_public(MulBase(None).public_key(&d).unwrap());
        if let Some(adx) = HaveAdxForVg::check() {
            let adx = MulBase(Some(adx))
                .public_key(&d)
                .map(crate::low::ct::into_public);
            assert_eq!(adx, Some(base));
        }
        assert_eq!(MulBase(None).public_key(&[0; 48]), None);
        assert_eq!(MulBase::check().unwrap().public_key(&[0xff; 48]), None);
    }

    #[test]
    fn verify_matches_wycheproof() {
        if let Some(vg) = Verify::check() {
            crate::test::vg_ec::check_verify_p384(|public, e, sig| vg.ecdsa_verify(public, e, sig));
        }
    }
}
