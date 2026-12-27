# [M] Drop hand-maintained aarch64 8-way AES-192-GCM assembly and 192-only proofs

## Goal

Preserve `rind::aead::AES_192_GCM` and `rind::cipher::AES_192` public APIs (maintaining full `rind-aws-lc-rs` parity), extract the shared key-size-agnostic AArch64 AES/GHASH lemmas currently living inside `AesGcm8x192{Ops,Memory}.lean`, delete the hand-maintained aarch64 8-way AES-192-GCM assembly kernels (`enc192`/`dec192`) and their 192-only Lean proof modules, route aarch64 AES-192-GCM through the existing generic AES-CTR + GHASH (crypto-ext / VPAES) path, and record paired `swole` measurements (plus any `benchmarks/gaps.toml` entries) on SHA-3 aarch64 hardware.

Non-goals: removing `AES_192_GCM` or `AES_192` from `rind` or `rind-aws-lc-rs`, or weakening AES-128-GCM, AES-256-GCM, VPAES, or GHASH proofs on `aarch64`.

## Plan

Decided 2026-12-27 (maintainer, `/quest-plan` first-principles audit): ✅ keep AES-192 public APIs for `rind-aws-lc-rs` parity, but delete the hand-maintained aarch64 8-way AES-192-GCM assembly and its 192-only Lean proofs, falling back to generic AES-CTR + GHASH even though `docs/benchmarks.md` publishes 19 `aes192-gcm` rows where longer messages slow down on the composed path (at 16 KB, published tier ratios against the fastest comparable library are `0.74` on `aarch64` vs `1.05` on `no SHA-3`, while short messages tie or favor `no SHA-3`, pending the paired `aws-lc-rs` measurements below), since AES-192-GCM is unused in TLS 1.3 and QUIC and does not justify maintaining bespoke hand-written 8-way assembly (rejected: removing AES-192 from `rind` and diverging from `aws-lc-rs`; keeping bespoke aarch64 8-way AES-192-GCM assembly and proofs).

Implementation steps:

1. **Prerequisite — extract shared key-size-agnostic AArch64 AES/GHASH lemmas:**
   - Move the shared definitions and lemmas out of `proofs/Rind/Aarch64/AesGcm8x192Ops.lean` (imported by `AesBlock.lean`, `AesGcmShortHash.lean`, `GhashPmullSteps.lean`, `GhashNeonProduct.lean`, `GhashNeonReduce.lean`, and `Vpaes.lean`) and `proofs/Rind/Aarch64/AesGcm8x192Memory.lean` (imported by `VpaesMode.lean`, ensuring no dependency on the 192 main loop, layout, or `RindIsa` program remains) into neutrally named AArch64 modules (e.g., `AesGcmOps.lean` / `AesGcmMemory.lean`).
   - Update those seven importers plus `proofs/Rind/Aarch64/AesGcmLong.lean`, `proofs/Rind/Aarch64/Boundary/AesGcm.lean`, and `proofs/verified-garbage/RindIsa/Proven/AArch64/AesGcm.lean` so AES-128-GCM, AES-256-GCM, single-block AES, VPAES, and PMULL/NEON GHASH proofs import zero `AesGcm8x192*` or `AesGcm192*` modules.
2. **Rust routing & assembly deletion:**
   - Delete `rind/src/low/aarch64/aes_gcm/{enc,dec}192.{apple,linux}.s` and their Rust wrappers/dispatch arms in `rind/src/low/aarch64/aes_gcm*.rs`.
   - Route aarch64 AES-192-GCM cleanly through the existing hardware/VPAES AES-CTR + GHASH composed path (verified against all existing AES-192-GCM Wycheproof, ACVP, and `rind-aws-lc-rs` differential tests).
3. **192-only proof & ABI cleanup:**
   - Delete `proofs/Rind/Aarch64/AesGcm192.lean`, `AesGcm192Layout.lean`, all remaining 192-only `proofs/Rind/Aarch64/AesGcm8x192*.lean` modules, and `proofs/verified-garbage/RindIsa/AArch64/AesGcm8x192.lean`.
   - Remove `AesGcm8x192` / `aesgcm` 192-only bindings from `admin/assembly-wrapper-bindings`, `admin/aarch64-words`, `admin/prove`, `admin/prove-bytes`, `admin/apple-bytes`, `admin/lean-modules`, `admin/lean-reviewed`, `proofs/Rind/Aarch64/{Axioms,Release/*}.lean`, `proofs/allowed-axioms.jsonl`, and `benchmarks/verified.toml`.
   - Update `ALGORITHMS.md`, `proofs/docs/trust-base.md`, `proofs/ledger/aarch64.md`, and `docs/audit/scope.md`.
4. **Benchmark & verify:**
   - Run paired `swole` benchmarks of `aes192-gcm` against `aws-lc-rs` on an aarch64 SHA-3 Linux host (`azure-arm`) and Apple silicon (`mini`), record the exact delta in the PR body, and add/update `benchmarks/gaps.toml` for any published `aes192-gcm` row exceeding `1.10×`.
   - Run `just ci`, `just prove lean --changed` (confirming AES-128-GCM, AES-256-GCM, AES block, VPAES, and GHASH proofs all pass), `admin/ledger check`, and `cargo nextest run -p rind -p rind-aws-lc-rs -- aes_192`.

## Related

- [Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement](/quest/m1/foundations/armpilot-discharge-vg.md) - removes `gcm8x192` from the AArch64 calling-rule migration surface
- [Replace bespoke ABI bindings with one generic calling-convention descriptor per architecture](/quest/m1/foundations/generic-abi-descriptor.md) - retires `Aarch64/AesGcm192` without migrating it
