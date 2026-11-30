//! Constant-time checks for the secret paths this crate adds over rind, run under valgrind by
//! `admin/ctgrind`.
//!
//! Secret inputs are marked undefined, so memcheck flags any branch or memory
//! index that depends on them. Outputs that are public by design are marked
//! defined before the test checks them. The wrappers copy no key: each passes
//! the bytes it is given to rind, which marks and wipes what it keeps.
//! RSA's import has no test here: `rsa` 0.9 keeps its private integers in
//! `num-bigint-dig`, whose storage is private and whose arithmetic is variable
//! time, so there is nothing of the key to mark secret in place; rind's own
//! ctgrind tests cover its RSA signing.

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
            use rind_signature::$module::ecdsa::{DerSignature, Signature, SigningKey};
            use signature::{Signer, Verifier};
            let mut scalar = [0x11u8; $len];
            scalar[0] = 0;
            secret(&scalar);
            let key = SigningKey::from_slice(&scalar).unwrap();
            let fixed: Signature = key.try_sign(b"public message").unwrap();
            let der: DerSignature = key.try_sign(b"public message").unwrap();
            public(&fixed.to_bytes()[..]);
            public(der.as_bytes());
            key.verifying_key()
                .verify(b"public message", &fixed)
                .unwrap();
            // Comparing and cloning keys reads both scalars.
            let equal = key == key.clone();
            public(&equal);
            assert!(equal);
        }
    };
}

ecdsa!(ecdsa_p256_scalar, p256, 32);
ecdsa!(ecdsa_p384_scalar, p384, 48);
ecdsa!(ecdsa_p521_scalar, p521, 66);
