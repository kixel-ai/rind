// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! PBKDF2 (Password-Based Key Derivation Function 2).
//!
//! PBKDF2 is standardized in [RFC 8018](https://datatracker.ietf.org/doc/html/rfc8018#section-5.2).

use core::fmt;
use core::num::NonZeroU32;

use super::digest::RawDigest;
use super::hmac;
use crate::Error;
use crate::low::{Entry, ct, ct_equal_word};

/// A PBKDF2 algorithm, chosen by one of this module's constants.
#[derive(PartialEq, Eq)]
pub struct Algorithm {
    hmac: &'static hmac::Algorithm,
}

impl fmt::Debug for Algorithm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Algorithm").field(self.hmac).finish()
    }
}

/// PBKDF2-HMAC-SHA1, for legacy formats only.
///
/// PBKDF2 does not rely on SHA-1's broken collision resistance, and formats
/// such as WPA2 and older PKCS#12 files still require it.
pub static PBKDF2_HMAC_SHA1: Algorithm = Algorithm {
    hmac: &hmac::HMAC_SHA1,
};

/// PBKDF2-HMAC-SHA256.
pub static PBKDF2_HMAC_SHA256: Algorithm = Algorithm {
    hmac: &hmac::HMAC_SHA256,
};

/// PBKDF2-HMAC-SHA384.
pub static PBKDF2_HMAC_SHA384: Algorithm = Algorithm {
    hmac: &hmac::HMAC_SHA384,
};

/// PBKDF2-HMAC-SHA512.
pub static PBKDF2_HMAC_SHA512: Algorithm = Algorithm {
    hmac: &hmac::HMAC_SHA512,
};

/// A secret, such as a password, keyed once for every salt it derives with; wiped on drop.
pub struct Secret(hmac::Key);

impl fmt::Debug for Secret {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Secret")
            .field("algorithm", &self.0.id())
            .finish_non_exhaustive()
    }
}

impl Secret {
    /// Keys `algorithm` with `secret`, which may be any length.
    pub fn new(algorithm: &'static Algorithm, secret: &[u8]) -> Self {
        Self(hmac::Key::new(algorithm.hmac, secret))
    }

    /// Fills `out` with the key derived from `salt` over `iterations` rounds.
    ///
    /// Each hash length of `out` costs another `iterations` rounds, which
    /// slows the defender but not an attacker, who needs only the first, so
    /// expand one hash's length with HKDF for more. The cost is linear in
    /// `iterations`, so cap any taken from untrusted input, such as PBES2 or
    /// PKCS#12 parameters.
    ///
    /// Fails with [`Error::WrongLength`], leaving `out` unchanged, if `out`
    /// is empty or longer than PBKDF2 allows. Give `out` at least the HMAC
    /// output's length for a stored password hash: [`Secret::verify`] refuses
    /// a shorter one.
    pub fn derive(&self, iterations: NonZeroU32, salt: &[u8], out: &mut [u8]) -> Result<(), Error> {
        let _entry = Entry::new_secret();
        self.check_len(out.len())?;
        let salted = self.salted(salt);
        let hash_len = self.0.algorithm().tag_len();
        #[expect(
            clippy::arithmetic_side_effects,
            clippy::indexing_slicing,
            reason = "offset < out.len() from the range, so len <= out.len() - offset and len <= hash_len"
        )]
        for (index, offset) in (1..=u32::MAX).zip((0..out.len()).step_by(hash_len)) {
            let block = self.block(&salted, iterations, index);
            let len = hash_len.min(out.len() - offset);
            out[offset..offset + len].copy_from_slice(&block.as_ref()[..len]);
        }
        Ok(())
    }

    /// Checks in constant time that `previously_derived` is what [`Secret::derive`] makes for `salt` and `iterations`.
    ///
    /// The key derived is as long as `previously_derived`. Fails with
    /// [`Error::WrongLength`] if that is shorter than the HMAC output or
    /// longer than PBKDF2 allows, and with [`Error::BadSignature`] if the keys
    /// differ. A truncated stored value is refused because it is easier to
    /// match.
    pub fn verify(
        &self,
        iterations: NonZeroU32,
        salt: &[u8],
        previously_derived: &[u8],
    ) -> Result<(), Error> {
        let _entry = Entry::new_secret();
        if previously_derived.len() < self.0.algorithm().tag_len() {
            return Err(Error::WrongLength);
        }
        self.check_len(previously_derived.len())?;
        // Block by block, so verifying needs no buffer as long as the key.
        let salted = self.salted(salt);
        let hash_len = self.0.algorithm().tag_len();
        // A word, 0 or 1, rather than a bool: PowerPC keeps a bool carried
        // around a loop in a condition register bit, and without `isel`
        // makes it a value with a branch.
        let mut equal = 1u64;
        #[expect(
            clippy::arithmetic_side_effects,
            clippy::indexing_slicing,
            reason = "offset < previously_derived.len() from the range, so len fits both slices"
        )]
        for (index, offset) in (1..=u32::MAX).zip((0..previously_derived.len()).step_by(hash_len)) {
            let block = self.block(&salted, iterations, index);
            let len = hash_len.min(previously_derived.len() - offset);
            equal &= ct_equal_word(
                &block.as_ref()[..len],
                &previously_derived[offset..offset + len],
            );
        }
        match ct::into_public(equal) {
            1 => Ok(()),
            _ => Err(Error::BadSignature),
        }
    }

    // RFC 8018 numbers blocks with a 32-bit counter starting at 1.
    fn check_len(&self, len: usize) -> Result<(), Error> {
        let blocks = len.div_ceil(self.0.algorithm().tag_len());
        if blocks == 0 || blocks > u32::MAX as usize {
            Err(Error::WrongLength)
        } else {
            Ok(())
        }
    }

    // The secret's HMAC with the salt absorbed, which begins every block's
    // first message.
    fn salted(&self, salt: &[u8]) -> hmac::Streaming {
        let mut salted = self.0.start();
        salted.update(salt);
        salted
    }

    // RFC 8018's block `index` of the key, `T_index`, from `salted`.
    //
    // A function each caller loops over, rather than one loop handing each
    // block to a closure, which Aeneas mistranslates when it captures `&mut`.
    fn block(&self, salted: &hmac::Streaming, iterations: NonZeroU32, index: u32) -> RawDigest {
        let mut ctx = salted.clone();
        ctx.update(&index.to_be_bytes());
        let mut t = ctx.finish();
        // One iteration chains nothing, so skips the call.
        if iterations.get() > 1 {
            self.0.chain(&mut t, iterations.get());
        }
        t
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const ONE: NonZeroU32 = NonZeroU32::MIN;

    static ALGORITHMS: [&Algorithm; 4] = [
        &PBKDF2_HMAC_SHA1,
        &PBKDF2_HMAC_SHA256,
        &PBKDF2_HMAC_SHA384,
        &PBKDF2_HMAC_SHA512,
    ];

    #[test]
    fn algorithms_are_distinct() {
        crate::test::assert_distinct(&ALGORITHMS);
    }

    #[test]
    fn lengths() {
        for algorithm in ALGORITHMS {
            let secret = Secret::new(algorithm, b"password");
            assert_eq!(
                secret.derive(ONE, b"salt", &mut []),
                Err(Error::WrongLength)
            );

            // Derive takes any non-empty length, but verify refuses a
            // stored key shorter than the HMAC output, even a true prefix.
            let hash_len = algorithm.hmac.tag_len();
            let mut key = vec![0u8; hash_len + 1];
            secret.derive(ONE, b"salt", &mut key).unwrap();
            assert_eq!(secret.verify(ONE, b"salt", &[]), Err(Error::WrongLength));
            assert_eq!(
                secret.verify(ONE, b"salt", &key[..hash_len - 1]),
                Err(Error::WrongLength)
            );
            assert_eq!(secret.verify(ONE, b"salt", &key[..hash_len]), Ok(()));
            assert_eq!(secret.verify(ONE, b"salt", &key), Ok(()));

            // RFC 8018's 32-bit block counter bounds the length, which
            // only the check can reach without allocating it. On a 32-bit
            // target no length reaches it.
            match (u32::MAX as usize).checked_mul(hash_len) {
                Some(most) => {
                    assert_eq!(secret.check_len(most), Ok(()));
                    assert_eq!(secret.check_len(most + 1), Err(Error::WrongLength));
                }
                None => assert_eq!(secret.check_len(usize::MAX), Ok(())),
            }
        }
    }

    #[test]
    fn verify_checks_every_byte() {
        // Two whole SHA-256 blocks and a partial third, so a flip in any
        // block, including the partial one, must be caught.
        let iterations = NonZeroU32::new(3).unwrap();
        let secret = Secret::new(&PBKDF2_HMAC_SHA256, b"password");
        let mut key = [0u8; 70];
        secret.derive(iterations, b"salt", &mut key).unwrap();
        assert_eq!(secret.verify(iterations, b"salt", &key), Ok(()));

        for i in 0..key.len() {
            let mut wrong = key;
            wrong[i] ^= 1;
            assert_eq!(
                secret.verify(iterations, b"salt", &wrong),
                Err(Error::BadSignature)
            );
        }
        let other = NonZeroU32::new(4).unwrap();
        assert_eq!(
            secret.verify(other, b"salt", &key),
            Err(Error::BadSignature)
        );
        assert_eq!(
            secret.verify(iterations, b"pepper", &key),
            Err(Error::BadSignature)
        );
    }

    #[test]
    fn secret_password() {
        // Under `admin/ctgrind`, nothing may branch on or index by the
        // password or anything derived from it, until the derived key or
        // verify's answer is declassified. Passwords longer than a block are
        // hashed first.
        let iterations = NonZeroU32::new(3).unwrap();
        for algorithm in ALGORITHMS {
            for password_len in [16, 200] {
                let mut password = vec![0x5a; password_len];
                let mut wanted = [0u8; 300];
                Secret::new(algorithm, &password)
                    .derive(iterations, b"salt", &mut wanted)
                    .unwrap();

                ct::secret_slice(&mut password);
                let secret = Secret::new(algorithm, &password);
                let mut got = [0u8; 300];
                secret.derive(iterations, b"salt", &mut got).unwrap();
                ct::public_slice(&mut got);
                assert_eq!(got, wanted);
                for len in [100, 300] {
                    assert_eq!(secret.verify(iterations, b"salt", &wanted[..len]), Ok(()));
                }
            }
        }
    }

    // What valgrind hides, for `admin/ct-sde`: PBKDF2-HMAC-SHA256's round
    // loop on the SHA extensions, with secret passwords of each length class
    // (hashed first past a block) over several rounds, deriving a partial
    // second block and verifying it. The name's `hmac` picks Arrow Lake.
    #[cfg(rind_backend = "x86_64")]
    #[test]
    #[ignore = "admin/ct-sde runs it under Intel SDE"]
    fn ct_sde_pbkdf2_hmac_sha256() {
        use crate::low::ct_sde;

        assert!(is_x86_feature_detected!("sha"), "the SHA extensions");
        let seed = ct_sde::seed().to_le_bytes();
        let bytes = |n| seed.iter().cycle().take(n).copied().collect::<Vec<u8>>();
        let iterations = NonZeroU32::new(3).unwrap();
        for password_len in [16, 200] {
            let password = bytes(password_len);
            let secret = ct_sde::traced(|| Secret::new(&PBKDF2_HMAC_SHA256, &password));
            assert!(core::ptr::eq(secret.0.algorithm(), &hmac::HMAC_SHA256));
            let mut key = [0u8; 40];
            ct_sde::traced(|| secret.derive(iterations, b"salt", &mut key)).unwrap();
            ct_sde::traced(|| secret.verify(iterations, b"salt", &key)).unwrap();
        }
    }

    // What valgrind hides, for `admin/ct-qemu`: PBKDF2-HMAC-SHA384 and
    // PBKDF2-HMAC-SHA512 over rind's loop on aarch64's SHA-512 instructions,
    // which rind takes only with SHA3.
    #[cfg(rind_backend = "aarch64")]
    #[test]
    #[ignore = "admin/ct-qemu runs it under qemu"]
    fn ct_qemu_pbkdf2() {
        use crate::low::ct_qemu;

        assert!(std::arch::is_aarch64_feature_detected!("sha3"), "SHA3");
        let seed = ct_qemu::seed().to_le_bytes();
        let bytes = |n| seed.iter().cycle().take(n).copied().collect::<Vec<u8>>();
        let iterations = NonZeroU32::new(3).unwrap();
        for algorithm in [&PBKDF2_HMAC_SHA384, &PBKDF2_HMAC_SHA512] {
            for password_len in [16, 200] {
                let password = bytes(password_len);
                let secret = ct_qemu::traced(|| Secret::new(algorithm, &password));
                let mut key = [0u8; 300];
                ct_qemu::traced(|| secret.derive(iterations, b"salt", &mut key)).unwrap();
                for len in [100, 300] {
                    ct_qemu::traced(|| secret.verify(iterations, b"salt", &key[..len])).unwrap();
                }
            }
        }
    }
}
