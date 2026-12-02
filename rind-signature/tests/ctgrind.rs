//! Constant-time checks for the secret paths this crate adds over rind, run under valgrind by
//! `admin/ctgrind`.
//!
//! Secret inputs are marked undefined, so memcheck flags any branch or memory
//! index that depends on them. Outputs that are public by design are marked
//! defined before the test checks them. The wrappers copy no key: each passes
//! the bytes it is given to rind, which marks and wipes what it keeps.
//! RSA has no test here: this line only verifies, with public keys.

use crabgrind::memcheck::{self, MemState};
use crabgrind::valgrind::{self, RunningMode};

/// Marks `value` secret: memcheck flags any branch or index that depends on it.
fn secret<T: ?Sized>(value: &T) {
    mark(value, MemState::Undefined);
}

/// Marks `value` public, so the test may branch on it.
fn public<T: ?Sized>(value: &T) {
    mark(value, MemState::Defined);
}

fn mark<T: ?Sized>(value: &T, state: MemState) {
    if let RunningMode::Valgrind = valgrind::running_mode() {
        memcheck::mark_memory((value as *const T).cast(), size_of_val(value), state).unwrap();
    }
}

#[test]
fn ed25519_seed() {
    use signature::{Signer, Verifier};
    let seed = [0x9du8; 32];
    secret(&seed);
    let key = rind_signature::ed25519::SigningKey::from_bytes(&seed);
    let signature = key.try_sign(b"public message").unwrap();
    public(&signature.to_bytes()[..]);
    key.verifying_key()
        .verify(b"public message", &signature)
        .unwrap();
    // Comparing and cloning keys reads both seeds.
    let other = rind_signature::ed25519::SigningKey::from_bytes(&[0x9eu8; 32]);
    secret(&other);
    let equal = key == other.clone();
    public(&equal);
    assert!(!equal);
}

macro_rules! ecdsa {
    ($test:ident, $module:ident, $len:expr) => {
        #[test]
        fn $test() {
            use rind_signature::$module::ecdsa::{Signature, SigningKey, VerifyingKey};
            use signature::{Signer, Verifier};
            let mut scalar = [0x11u8; $len];
            scalar[0] = 0;
            secret(&scalar);
            let key = SigningKey::from_slice(&scalar).unwrap();
            let fixed: Signature = key.try_sign(b"public message").unwrap();
            public(&fixed.to_bytes()[..]);
            VerifyingKey::from(&key)
                .verify(b"public message", &fixed)
                .unwrap();
            // Comparing and cloning keys reads both scalars.
            let equal = key == key.clone();
            public(&equal);
            assert!(equal);
        }
    };
}

/// `SigningKey::random` draws a scalar's bytes from a caller's generator, which
/// is secret, and refuses the ones rind would.
macro_rules! random {
    ($test:ident, $module:ident) => {
        #[test]
        fn $test() {
            use rand_core::{CryptoRng, RngCore};
            use rind_signature::$module::ecdsa::{Signature, SigningKey, VerifyingKey};
            use signature::{Signer, Verifier};

            struct Secret;
            impl RngCore for Secret {
                fn next_u32(&mut self) -> u32 {
                    unreachable!()
                }
                fn next_u64(&mut self) -> u64 {
                    unreachable!()
                }
                fn fill_bytes(&mut self, dest: &mut [u8]) {
                    dest.fill(0x11);
                    secret(&*dest);
                }
                fn try_fill_bytes(&mut self, dest: &mut [u8]) -> Result<(), rand_core::Error> {
                    self.fill_bytes(dest);
                    Ok(())
                }
            }
            impl CryptoRng for Secret {}

            let key = SigningKey::random(&mut Secret);
            let fixed: Signature = key.try_sign(b"public message").unwrap();
            public(&fixed.to_bytes()[..]);
            VerifyingKey::from(&key)
                .verify(b"public message", &fixed)
                .unwrap();
        }
    };
}

random!(random_p256, p256);
random!(random_p384, p384);
random!(random_p521, p521);

ecdsa!(ecdsa_p256_scalar, p256, 32);
ecdsa!(ecdsa_p384_scalar, p384, 48);
ecdsa!(ecdsa_p521_scalar, p521, 66);
