# [M] Replace x86_64 and aarch64 Argon2id SIMD intrinsics with assembly

## Goal

The remaining work is to replace the five SIMD Argon2id compression kernels (x86_64 SSSE3, AVX2, AVX-512, aarch64 NEON and SHA3 `xar`) with self-contained `global_asm!` routines, remove the intrinsic-specific Lean models, and add functional and leakage proofs against `Rind.Argon2.BlockSpec` within `AGENTS.md`'s 3% speed budget. The x86_64 kernels now have assembly entry points that preserve the existing intrinsic implementations while the proof and byte inventory migration is completed.

## Plan

Decided 2026-12-18 (maintainer, `/quest-plan`): ✅ replace `low/{x86_64,aarch64}` SIMD-intrinsic Rust kernels with minimal `global_asm!` routines where no audited upstream assembly exists, landing in parallel with `x86-kraken-isa-refinement` and `armpilot-discharge-vg` (rejected: keeping Rust intrinsics with SymCrypt axioms; Lean-generator-only emission; gating on ISA grounding first).

- Replace all five SIMD block-compression kernels (x86_64 SSSE3, AVX2, AVX-512; aarch64 NEON and SHA3 `xar` in `rind/src/low/aarch64/argon2.rs`'s `mod sha3`, dispatched ahead of NEON on Apple silicon) with self-contained `global_asm!` routines taking `(dst: *mut [u64; 128], a: *const [u64; 128], b: *const [u64; 128], xor_dst: bool)` (SysV + Win64 on x86_64; Linux + Apple on aarch64), keeping the scalar block loop and RFC 9106 data-dependent addressing declassification in `low::generic` / `mid`.
- Prove all five assembly compression routines (including the aarch64 SHA3 `xar` path) in Lean against `Rind.Argon2.BlockSpec` (matching the existing `Argon2{Neon,Avx2,Ssse3,Avx512}` block theorems) and prove their constant-time leakage contracts (the block compression itself is strictly data-independent).
- Delete `proofs/Rind/Argon2{Neon,Avx2,Ssse3,Avx512}/DriverModel.lean`, their `FunsExternal.lean` intrinsic bindings, and `proofs/Rind/X86_64/Argon2Simd.lean` (removing `Argon2Simd` references from `admin/simd-vectors.rs`, `admin/avx512-vectors.rs`, `admin/spec-tests/check-core-models`, `admin/lean_foundations.py`, and `proofs/README.md`).
- Verify emitted bytes (`admin/prove bytes`, `admin/apple-bytes`), `admin/prove lean`, `admin/ctgrind` (preserving RFC 9106 pass-1-second-half index declassification), `admin/ct-sde`, `admin/ct-qemu`, `admin/ct-vartime`, and paired `swole` Argon2id benchmarks.

## Waiting

- Maintainer: decide whether to land the x86 entry-point checkpoint while the intrinsic-to-assembly proof migration remains open
  - Keep the checkpoint as a draft and continue the migration in this PR (Recommended)
  - Drop the checkpoint and restart once a complete assembly proof design is ready

## Related

- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - grounds x86_64 Lean ISA semantics for `✓`
- [Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement](/quest/m1/foundations/armpilot-discharge-vg.md) - grounds AArch64 Lean ISA semantics for `✓`
