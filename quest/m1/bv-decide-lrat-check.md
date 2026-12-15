# [M] Verify bv_decide LRAT certificates with a verified checker

## Goal

Every `bv_decide` / `bv_check` axiom across all local replay manifests in `proofs/`—covering both `Rind` / local path-dep libraries (`proofs/Rind`, `proofs/verified-garbage/RindIsa`, etc.) and `ArmPilot` (`admin/prove:2534-2542`, `proofs/verified-garbage/ArmPilot/Axioms.lean`)—has its generated LRAT unsatisfiability certificate verified by a formally verified LRAT checker (such as CakeML's `cake_lpr`, pinned in `flake.nix`) during `admin/prove lean` and `admin/prove vg`. This independently checks LRAT validity for the regenerated CNF. Compiled evaluation of the bit-blaster and CNF generator remains trusted. Today `admin/kernel-replay.lean` and `admin/external-kernels` currently only check the syntactic shape `@Eq Bool (verifyBVExpr exprDef certDef) true` without re-checking the proof certificates.

Non-goals: rewriting all 1,753+ `bv_decide` proofs to manual Lean tactics, or running an unverified C LRAT checker.

## Plan

Decided 2026-12-14 (maintainer, `/quest-plan`): ✅ verify every `bv_decide` LRAT certificate across both `Rind` and `ArmPilot` replay manifests with a formally verified checker (`cake_lpr`) instead of leaving 1,753+ compiled-checker axioms unchecked in the TCB (rejected: dropping; relying on Lean's compiled `verifyBVExpr` binary alone).

- **Pin a formally verified LRAT checker in `flake.nix`:**
  - Package `cake_lpr` (the CakeML-verified LRAT proof checker) from a pinned source revision in `flake.nix` and expose it in both the `prove` and `vg` devShells (and the Linux cache publication set) so both `admin/prove lean` and `admin/prove vg` (`arm_pilot`) have it available.
- **Export & verify `bv_decide` obligations + certificates across ALL replay paths:**
  - Audit how Lean 4.36's `bv_decide` stores `exprDef` and `certDef` (`BVLogicalExpr` + LRAT certificate) in `.olean` constants for each `._native.bv_decide.ax_*` axiom.
  - Add a Lean extractor tool (`admin/check-bv-lrat.lean` or a pass inside `admin/prove`) that enumerates every `._native.bv_decide.ax_*` constant across the complete local module manifests of BOTH `admin/prove lean` (`Rind` + local repo path deps) and `arm_pilot` (`ArmPilot`, `admin/prove:2534-2542`, `proofs/verified-garbage/ArmPilot/Axioms.lean:10-240`), failing closed if any axiom matches a different shape, extracts the expression and certificate, regenerates the corresponding CNF with Lean’s bit-blaster and clause numbering, runs `cake_lpr` on each (in parallel, cached by hashes of the generated CNF, certificate and pinned checker), and documents the verified bit-blasting theorem soundness boundary.
  - Add a negative fixture test confirming that a tampered LRAT certificate or mismatched CNF fails `admin/prove lean` (and `arm_pilot`).
- **Update TCB ledger & docs:**
  - Update `proofs/README.md`'s TCB & Axiom Ledger and `docs/audit/overview.md` to record `cake_lpr` verification of `bv_decide` certificates across `Rind` and `ArmPilot` and what remains in the bit-blaster TCB.
- **Validation:** measure end-to-end LRAT check wall time (expected seconds to low minutes in parallel across all certificates), run the negative fixture, and verify `admin/prove lean` and `arm_pilot` pass cleanly.

## Related

- [Drop con-ron, resolve nanoda on demand, and move nanoda to a weekly Rind-only check](/quest/m0/nightly-green/drop-con-ron-weekly-nanoda.md) - shifts verification budget from redundant Lean kernels to real TCB gaps
- [Compiled .olean and ledger checks audit compiler overrides and kernel bypasses](/quest/m1/olean-tcb-audit.md) - sibling TCB closure work
