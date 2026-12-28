// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! The portable backend: pure Rust, for every architecture without one of
//! rind's assembly backends, and the base armv7 builds on. Most is libcrux's
//! and HACL*'s, where whole operations are swapped in `mid`, and rind's own
//! portable code in `generic`: the NIST curves, RSA, ML-KEM, and SHA-2. Each
//! file names its source.
//!
//! It needs no CPU features, and each operation's time depends on no secret,
//! given a CPU whose multiply takes the same time for every operand.

// A 32-bit RISC-V core without the M extension multiplies through
// `__mulsi3` and `__muldi3`, loops over an operand's bits, so rind's secret
// arithmetic would run secret-dependent code there (docs/platforms.md). Zmmul
// cores are refused too, since stable `cfg(target_feature)` cannot see Zmmul
// (UPSTREAM.md, "Build scripts cannot see Zmmul or ARMv4T and ARMv5TE").
#[cfg(all(target_arch = "riscv32", not(target_feature = "m")))]
compile_error!(
    "rind needs a hardware multiply on 32-bit RISC-V: build for a target with the M extension, such as riscv32imc-unknown-none-elf"
);

// The esp LLVM, the only backend for Xtensa's ESP32s, adds two `u64`s with a
// branch on the low half's carry, so Poly1305's sums of secret products would
// branch on the secret (docs/platforms.md).
#[cfg(target_arch = "xtensa")]
compile_error!(
    "rind does not support Xtensa: its compiler adds two u64s with a branch on the carry, which would leak secrets through timing"
);

pub(crate) mod aes;
pub(crate) mod aes_cbc;
pub(crate) mod aes_ctr;
#[path = "../generic/aes_nohw.rs"]
mod aes_nohw;
pub(crate) mod bignum_eq;
#[cfg(rind_backend = "portable")]
pub(crate) mod chacha20;
#[cfg(rind_backend = "portable")]
pub(crate) mod cpu;
pub(crate) mod curve25519;
#[path = "../generic/ghash_nohw.rs"]
pub(crate) mod ghash_nohw;
#[cfg(rind_backend = "portable")]
pub(crate) mod keccak;
#[cfg(any(all(target_pointer_width = "32", not(rind_poly1305_32)), test))]
mod mac_poly1305;
pub(crate) mod poly1305;
#[cfg(rind_backend = "portable")]
pub(crate) mod sha;
