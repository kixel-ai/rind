# [M] Compare December mldsa-native sampling and NTT kernels

## Goal

Measure the new ML-DSA sampling, norm check and transform routines against rind and aws-lc-rs. Adopt faster proven implementations where they improve the published rows, recording the comparison if none do.

## Plan

- Compare mldsa-native through 91d59356, especially AArch64 a315a49b and a9e232d6, x86 b7ddf08a and fa0b153b, and AVX2 Barrett NTTs at 06583155. Check whether s2n-bignum already carries them before adding another import path.
- Preserve rejection order. Uniform sampling takes public input. Eta sampling takes secret bytes and may reveal only the rejected nibble positions. Under `rind/src/low/aarch64/`, preserve the `Public!` marks in `mldsa_rej_uniform_eta2_vartime.rs` and `mldsa_rej_uniform_eta4_vartime.rs` and the `secret_slice` call in `mldsa.rs` so ctgrind still checks accepted coefficients. Compare RustCrypto’s NEON and AVX2 NTTs (40bcd241 and 2864a363) as independent designs. Check differential vectors, instruction bytes, constant-time coverage, and affected Lean proofs on Azure for any port.
