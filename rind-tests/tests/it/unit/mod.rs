// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

#[cfg(not(feature = "proof"))]
mod aead;
#[cfg(not(feature = "proof"))]
mod ct;
#[cfg(not(feature = "proof"))]
mod high {
    mod agreement;
    mod argon2;
    mod constant_time;
    mod digest;
    mod hkdf;
    mod hmac;
    mod hpke;
    mod kem;
    mod oaep;
    mod signature;
}

#[cfg(all(
    feature = "proof",
    any(rind_backend = "aarch64", rind_backend = "portable"),
    not(any(miri, target_family = "wasm"))
))]
mod proof;
