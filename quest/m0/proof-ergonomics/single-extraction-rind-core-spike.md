# [M] Spike single-extraction target-independent mid/sha2 over a KernelSet trait

## Goal

Prove by working pilot on SHA-2 (`rind/src/mid/sha2.rs`) that extracting a target-independent `mid/` module parameterized over a sealed `Sha2Kernel` trait lets Charon/Aeneas translate SHA-2 **once** (instead of across all five target triples) and lets Lean verify `mid/sha2.rs` once parametrically over a `Sha2KernelSpec` typeclass, instantiating `X86_64`, `Aarch64`, `Armv7`, `Portable`, and `Mcu` without `admin/lean-copies` or comment-directive preprocessing, with zero performance regression against `aws-lc-rs` and zero `benchmarks/verified.toml` verdict regressions.

Non-goals: migrating `mid/aes_gcm.rs` or `mid/ed25519.rs` in this spike (tracked separately once in-flight PRs `#2970` and `#2976` land), extracting `rind-low` into a separate published crate (`/quest/m4/extract-rind-low.md`), changing `rind::digest`'s public API, or weakening Lean kernel replay / `CODEOWNERS` foundation rules.

## Plan

Decided 2026-12-26 (maintainer, `/quest-plan` clean-room architecture):
- ✅ Run a `[M]` single-extraction `KernelSet` pilot on `SHA-2` (`rind/src/mid/sha2.rs`) to validate eliminating 5× Charon re-extraction and `admin/lean-copies` without conflicting with in-flight PRs `#2970` (`monomorphic-aead`) and `#2976` (`fiat-curve25519-replace-dalek`) (rejected: piloting on `Ed25519` or `AES-GCM` immediately; deferring behind `extract-rind-low.md`).

Implementation guidance:
1. **Target-independent `Sha2Kernel` seam (`rind/src/mid/sha2.rs`, `rind/src/low/hash.rs`):**
   - Define a sealed, Aeneas-clean trait `Sha2Kernel` (no `UnwindSafe`/`RefUnwindSafe` supertraits, no self-referential trait methods per `AeneasVerif/aeneas#1264` and `#1642`) covering SHA-256 and SHA-512 block compression and finishing, with zero `#[cfg(rind_backend)]` inside `mid/sha2.rs`.
   - Implement `Sha2Kernel` for each backend's zero-sized marker in `low/hash.rs` (keeping `#[inline(always)]` on thin forwarding shims so monomorphization generates identical assembly calls).
2. **Single Charon/Aeneas extraction + parametric Lean proof:**
   - Extract `mid/sha2` once into a target-independent Lean module (`proofs/Rind/Sha2Core/` or equivalent under `proofs/.generated/` once isolated) rather than translating it separately inside `X86_64`, `Aarch64`, `Armv7`, `Portable`, and `Mcu`.
   - Prove the shared SHA-256 / SHA-384 / SHA-512 / SHA-512-256 streaming and padding theorems once parametrically over a Lean `Sha2KernelSpec` typeclass, and keep each target's proof file as a thin instantiation discharging only that target's `compress` / `finish` kernel contract while preserving every theorem name in `benchmarks/verified.toml`.
   - Remove the converted SHA-2 entries from `admin/lean-copies` (or `proofs/copies.toml` once `isolate-generated-lean-and-copies-manifest.md` lands) and `admin/prove`'s copy rewrites where superseded.
3. **Measure & validate:**
   - Run `just prove lean --changed`, `admin/test-lean-dependencies`, `admin/ledger check`, `just ci`, and paired `swole` benchmarks on SHA-256 / SHA-384 / SHA-512 (small and 16 KiB buffers) confirming zero performance regression.
   - Record before/after Charon extraction count, Lake build time, and any Aeneas trait-extraction friction in the PR body, and file follow-up quests to generalize the pattern to `mid/ed25519.rs` and `mid/aes_gcm.rs` (retiring `mid/portable/` swaps) if the spike succeeds.

## Hosts

- linux - Charon/Aeneas extraction and Lean proof checking run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Convert multi-target comment-directive proofs into typeclass-parametric Lean modules](/quest/m0/proof-ergonomics/parametric-cross-target-proofs.md) - complementary Lean-side typeclass conversion for existing copied proofs
- [Isolate generated Lean files in proofs/.generated/ and replace sed copy hacks with copies.toml](/quest/m0/proof-ergonomics/isolate-generated-lean-and-copies-manifest.md) - isolates generated Aeneas outputs
- [Extract rind/src/low into a single internal rind-low crate](/quest/m4/extract-rind-low.md) - complementary crate-boundary split once `mid/` is backend-agnostic
- [Monomorphic typed digest, HMAC, HKDF, and PBKDF2 APIs](/quest/m1/foundations/monomorphic-digest-hmac-hkdf.md) - retires high-level digest/HMAC dispatch hand-models above `mid/sha2.rs`
