# [M] Eliminate VG specifications from top-level Rind theorems

## Goal

No top-level Rind theorem or `benchmarks/verified/` proof depends on `proofs/verified-garbage/VerifiedGarbage/Spec/*` in its statement or trust base: every standard specification is owned as one minimal spec in Rind (grounded in verbatim vendored upstream Lean such as `Rind.SymCrypt.*`, or proven equal to a hash-pinned `HUMAN_REVIEWED_FOUNDATIONS` `transliterated-spec` such as Vale FIPS 197 or eligible `tiny-spec`), and every VG routine theorem bridges via a Lean proof of spec equivalence.

## Plan

- Inventory every top-level Rind theorem that still reaches a `VerifiedGarbage.Spec.*` definition after [unify-ffi-axioms](/quest/m1/foundations/unify-ffi-axioms/README.md) converts the remaining 27 per-routine `*_ffi` axioms (3 on AArch64, 24 on x86_64) onto closed `CallDesc` ABI rules (every family already unified onto `aapcs64_call.vg*` or `sysv_x86_64_call.vg*` has zero `VerifiedGarbage.Spec` entries left in `benchmarks/lean-proofs.json`).
- Replace any remaining direct references to `VerifiedGarbage.Spec.*` in top-level statements with Rind's single canonical spec per algorithm, preferring verbatim vendored upstream Lean specs (`microsoft/SymCrypt`'s `feature/verifiedcrypto` Lean specs for FIPS 202 SHA-3, FIPS 203 ML-KEM, and FIPS 197 AES/AES-GCM CLMUL) over LLM-transliterated non-Lean upstream specs (`Vale`'s FIPS 197, which requires hash-pinned maintainer sign-off under `HUMAN_REVIEWED_FOUNDATIONS` `transliterated-spec`) or Rind-owned specs (which stay `?` until grounded or, if tiny, hash-pinned).
- Prove `VG.Spec.X = Rind.Spec.X` in Lean inside the glue modules so VG's specs drop out of every top-level theorem's TCB completely.
- Verify through the compiled dependency manifest (`benchmarks/lean-proofs.json`) that zero top-level Rind theorem statements or trusted axiom closures reference `VerifiedGarbage.Spec`.

- ✅ [Maintainer](https://github.com/kixel-ai/rind/pull/2169#issuecomment-7787152657) — require VG-free public statements and trusted axiom types. Checked proofs may use VG. Coordinate with [ABI unification](/quest/m1/foundations/unify-ffi-axioms/README.md). Rejected generating canonical FFI contracts here because the shared ABI axioms replace those contracts.

## Hosts

- linux - Lean proof checking runs on Linux (`azure-x64` or `azure-arm`)

## Required

- [Share closed ABI axioms by calling convention and assembly family](/quest/m1/foundations/unify-ffi-axioms/README.md) - replaces the remaining 27 per-routine VG `*_ffi` contracts with closed `CallDesc` ABI rules so `VerifiedGarbage.Spec.*` leaves trusted axiom types before the final sweep

## Related

- [Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement](/quest/m1/foundations/armpilot-discharge-vg.md) - discharges the ISA half on AArch64
- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - discharges the ISA half on x86_64
