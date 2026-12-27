// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Whole operations of rind built for `thumbv6m-none-eabi`, for `admin/ctgrind
//! thumbv6m`. The cases are the hosted suites' own, each included from its file.
//! That target has no `std` and so no libtest: this binary runs as a static
//! Linux program, on qemu-arm or under memcheck, and answers the arguments
//! nextest passes a test binary.
//!
//! Each `planted_leak_...` test leaks a secret, and `admin/ctgrind` fails it
//! unless memcheck reports it.

#![cfg_attr(target_os = "none", no_std, no_main)]

#[cfg(not(target_os = "none"))]
fn main() {}

#[cfg(target_os = "none")]
#[macro_use]
extern crate alloc;

#[cfg(target_os = "none")]
mod runtime;

#[cfg(target_os = "none")]
#[allow(
    dead_code,
    unused_imports,
    reason = "the hosted suites use the rest of these files"
)]
#[path = "../tests/it/unit"]
mod unit {
    mod ct;
    pub(crate) mod high {
        pub(crate) mod argon2;
        pub(crate) mod constant_time;
        pub(crate) mod hkdf;
        pub(crate) mod hpke;
        pub(crate) mod kem;
        pub(crate) mod oaep;
        pub(crate) mod signature;
    }

    #[cfg(rind_ctgrind)]
    pub(crate) mod planted {
        use alloc::vec::Vec;
        use core::hint::black_box;
        use rind::__ctgrind::{RunningMode, running_on_valgrind};

        pub(crate) fn runs_under_valgrind() {
            assert_eq!(running_on_valgrind(), RunningMode::Valgrind);
        }

        fn secret() -> Vec<u8> {
            let mut secret = vec![1; 32];
            super::ct::secret_slice(&mut secret);
            black_box(secret)
        }

        pub(crate) fn planted_leak_branch() {
            if secret()[0] & 1 == 1 {
                black_box(0);
            }
        }

        pub(crate) fn planted_leak_index() {
            black_box(black_box([0u8; 256])[usize::from(secret()[0])]);
        }

        // Through compiler_builtins' `memcmp`, which `admin/ct-vartime` does
        // not read.
        pub(crate) fn planted_leak_memcmp() {
            black_box(secret() == black_box(vec![1; 32]));
        }
    }

    /// `rind/src/test/qemu.rs` takes its secrets and marks from here.
    pub(crate) mod ct_qemu {
        pub(crate) fn extreme() -> bool {
            true
        }

        pub(crate) fn bytes<const N: usize>() -> [u8; N] {
            let mut bytes = core::array::from_fn(|i| i as u8);
            super::ct::secret_slice(&mut bytes);
            bytes
        }

        pub(crate) fn traced<T>(f: impl FnOnce() -> T) -> T {
            f()
        }
    }
}

// What `rind/src/test/qemu.rs` names in rind.
#[cfg(target_os = "none")]
use rind::{
    KeyPair, aead, agreement, cipher, digest, ecdsa, ed25519, hkdf, hmac, hpke, key_wrap, pbkdf2,
};
#[cfg(target_os = "none")]
mod low {
    pub(crate) use crate::unit::ct_qemu;
}
#[cfg(target_os = "none")]
#[path = "../../rind/src/test/qemu.rs"]
mod qemu;

#[cfg(target_os = "none")]
macro_rules! tests {
    ($($(#[$attr:meta])* $first:ident $(:: $rest:ident)+,)+) => {
        const TESTS: &[(&str, fn())] = &[$(
            $(#[$attr])*
            (
                concat!(stringify!($first) $(, "::", stringify!($rest))+),
                $first $(:: $rest)+,
            ),
        )+];
    };
}

#[cfg(target_os = "none")]
tests![
    #[cfg(rind_ctgrind)]
    unit::planted::runs_under_valgrind,
    #[cfg(rind_ctgrind)]
    unit::planted::planted_leak_branch,
    #[cfg(rind_ctgrind)]
    unit::planted::planted_leak_index,
    #[cfg(rind_ctgrind)]
    unit::planted::planted_leak_memcmp,
    unit::high::argon2::secret_password,
    unit::high::constant_time::contents_stay_secret,
    unit::high::hkdf::secret_ikm,
    unit::high::hpke::secret_decapsulation,
    unit::high::hpke::secret_key_derivation,
    unit::high::kem::cloned_ciphertext_decapsulates,
    unit::high::kem::keys_load_in_constant_time,
    unit::high::kem::xwing_stays_secret,
    unit::high::oaep::stays_secret,
    unit::high::signature::byte_floor_takes_a_modulus_a_bit_short,
    unit::high::signature::ecdsa_generated_public_key_agrees_whichever_reads_first,
    unit::high::signature::ed25519_seed_round_trips,
    unit::high::signature::ml_dsa_streams,
    unit::high::signature::rsa_signs_as_long_as_the_modulus,
    qemu::ct_qemu_aead_pieces,
    qemu::ct_qemu_aes,
    qemu::ct_qemu_aes_gcm,
    qemu::ct_qemu_agreement_keys,
    qemu::ct_qemu_chacha20_poly1305,
    qemu::ct_qemu_digest,
    qemu::ct_qemu_ecdh,
    qemu::ct_qemu_ecdsa,
    qemu::ct_qemu_ecdsa_keys,
    qemu::ct_qemu_ed25519,
    qemu::ct_qemu_ed25519_keys,
    qemu::ct_qemu_failures,
    qemu::ct_qemu_hkdf,
    qemu::ct_qemu_hkdf_keys,
    qemu::ct_qemu_hmac,
    qemu::ct_qemu_hpke,
    qemu::ct_qemu_pbkdf2,
    qemu::ct_qemu_streaming,
    qemu::ct_qemu_x25519,
];
