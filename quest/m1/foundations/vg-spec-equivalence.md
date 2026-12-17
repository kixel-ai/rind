# [M] Eliminate VG specifications from top-level Rind theorems

## Goal

No top-level Rind theorem or `benchmarks/verified.toml` proof depends on `proofs/verified-garbage/VerifiedGarbage/Spec/*` in its statement or trust base: every standard specification is owned as one minimal spec in Rind (or imported from an audited upstream such as SymCrypt FIPS 202 or Vale FIPS 197), and every VG routine theorem bridges via a Lean proof of spec equivalence.

## Plan

- Inventory every top-level Rind theorem that currently states its contract against a `VerifiedGarbage.Spec.*` definition (notably FIPS 204 / ML-DSA, plus any remaining AES, ChaCha20, Curve25519, NIST, RSA, SHA-2, PBKDF2, or ML-KEM bridges).
- Replace direct references to `VerifiedGarbage.Spec.*` in top-level statements with Rind's single canonical spec per algorithm, preferring audited upstream Lean specs where they exist (such as `microsoft/SymCrypt`'s `feature/verifiedcrypto` Lean specs for FIPS 202 SHA-3, FIPS 203 ML-KEM, and FIPS 197 AES/AES-GCM CLMUL, and Vale's FIPS 197).
- Prove `VG.Spec.X = Rind.Spec.X` in Lean inside the glue modules so VG's specs drop out of every top-level theorem's TCB completely (the Lean + `nanoda` kernels check the equivalence).
- Verify through the compiled dependency manifest that zero top-level Rind theorem statements reference `VerifiedGarbage.Spec`.

- ✅ [Maintainer](https://github.com/kixel-ai/rind/pull/2169#issuecomment-7787152657) — require VG-free public statements and trusted axiom types. Checked proofs may use VG. Coordinate with [ABI unification](/quest/m1/foundations/unify-ffi-axioms.md). Rejected generating canonical FFI contracts here because the shared ABI axioms replace those contracts.

## Waiting

- ABI unification worker: Wait for [ABI unification](/quest/m1/foundations/unify-ffi-axioms.md) to replace all remaining trusted VG contracts. The [first stage](https://github.com/kixel-ai/rind/pull/2180) migrates ChaCha20-Poly1305, and the second the ChaCha20 stream, leaving 43 VG contracts (aarch64 RSA precompute joined meanwhile). Check the compiled axiom types again after the last conversion.

## Related

- [Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement](/quest/m1/foundations/armpilot-discharge-vg.md) - discharges the ISA half on AArch64
- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - discharges the ISA half on x86_64
- [Classify proof marks from compiled Lean dependency manifests](/quest/m1/foundations/kernel-mark-classifier.md) - enforces zero VG spec dependencies for `✓`
