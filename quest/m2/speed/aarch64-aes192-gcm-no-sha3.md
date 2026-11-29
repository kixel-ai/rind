# [M] aarch64 AES-192-GCM stitched kernel without SHA-3

## Goal

`aes192-gcm` and `aes192-gcm-open` close their 1.13-1.23x gap against `aws-lc-rs` on aarch64 cores with `aes` and `pmull` but without `FEAT_SHA3` (`no SHA-3` tier, such as Neoverse N1 / Graviton 2), while keeping AES-192-GCM formally verified with a `✓` on that tier via a Lean proof on VG's AArch64 model.

## Plan

- On aarch64 cores without `FEAT_SHA3`, `rind/src/low/aarch64/aes_gcm.rs` currently falls back to unstitched AES-CTR + PMULL GHASH for AES-192-GCM (only the 8-way `eor3` SHA-3 kernel is imported from `aws-lc`), costing 13-23% against `aws-lc-rs`.
- Import or write a stitched 4-way NEON/PMULL AES-192-GCM encrypt/decrypt kernel for whole blocks (matching the in-place interface of `aes_gcm.rs` and `s2n-bignum`'s 128/256-bit non-SHA3 kernels).
- Prove both functional correctness (against `Rind/S2nGcm.lean`, composing into `proofs/Rind/Aarch64/AesGcmLong.lean` and `AesGcmAead.lean`) and a VG-style leakage contract in Lean on VG's AArch64 model (`proofs/verified-garbage/RindIsa/`), cosimulated by `admin/prove vg`.
- Benchmark on aarch64 with `sha3` denied across 32 B to 16 KB, verify with Wycheproof, ACVP, and `ct-binsec`, and update `benchmarks/verified.toml` and `proofs/Rind/Aarch64/Axioms.lean`.

## Related

- [aarch64's eight-way AES-192-GCM kernels are proven](/quest/m4/verified/aes-gcm-aarch64-192.md) - proves the `FEAT_SHA3` 8-way AES-192-GCM path on the same Lean AArch64 model
