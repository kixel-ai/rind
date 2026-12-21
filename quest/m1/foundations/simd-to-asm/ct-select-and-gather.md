# [M] Replace x86_64 and aarch64 SIMD table select and RSA gather intrinsics with assembly

## Goal

`rind/src/low/{x86_64,aarch64}/bignum_point_select.rs` and `rind/src/low/x86_64/mont_exp.rs` (AVX2 RSA table gather) use no `core::arch` SIMD intrinsics: every constant-time table selection and gather path runs audited `s2n-bignum` assembly or minimal `global_asm!` proven in Lean for functional correctness and constant-time leakage, and `proofs/Rind/X86_64/PointSelectModel.lean`, `proofs/Rind/Aarch64/PointSelectModel.lean`, and `proofs/Rind/X86_64/GatherModel.lean` are deleted from `admin/lean_foundations.py` within `AGENTS.md`'s 3% speed budget.

## Plan

Progress 2026-12-19: this PR lands the x86_64 row-copy assembly and its functional and constant-time proof. The x86_64 and aarch64 point-select hand models remain open for follow-up PRs, as do the aarch64 implementation and model.

Decided 2026-12-18 (maintainer, `/quest-plan`): ✅ prefer audited upstream assembly (`s2n-bignum`) within the 3% speed budget, write minimal new `global_asm!` routines only for gaps, and land in parallel with `x86-kraken-isa-refinement` and `armpilot-discharge-vg` (rejected: keeping Rust intrinsics with SymCrypt axioms; Lean-generator-only emission; gating on ISA grounding first).

Progress 2026-12-20 (aarch64 slice): P-384 calls s2n-bignum's `bignum_copy_row_from_table` through an Aeneas-translated wrapper. P-521 calls a naked 18-word NEON selector, proven in Lean over RindIsa (functional contract, x30, taint-checked constant time), because s2n-bignum's routine regressed P-521 signing and key generation 12.5–13.9%. `proofs/Rind/Aarch64/PointSelectModel.lean` is deleted; the x86_64 point-select model remains.

- Measure `s2n-bignum`'s audited `bignum_copy_row_from_table*` routines (already vendored and HOL-Light-proven) against the current SIMD `bignum_point_select.rs` (P-384 / P-521 comb select on x86_64 and aarch64) and `mont_exp.rs` AVX2 gather on x86_64.
- Wherever `s2n-bignum` stays within 3% at every affected operation (ECDSA/ECDH P-384, P-521, RSA-2048/3072/4096 signing), switch directly to `s2n-bignum` and delete the bespoke SIMD path.
- Wherever a SIMD select/gather routine preserves a >3% win, replace the Rust intrinsic loop with a minimal `global_asm!` routine (SysV + Win64 on x86_64; Linux + Apple on aarch64), prove its functional contract (`Rind.RowSelect`) and constant-time leakage in Lean, and bind it with `admin/prove bytes` and `admin/apple-bytes`.
- Delete `proofs/Rind/X86_64/PointSelectModel.lean`, `proofs/Rind/Aarch64/PointSelectModel.lean`, and `proofs/Rind/X86_64/GatherModel.lean` from `proofs/`, `admin/lean_foundations.py`, `admin/prove`, and `proofs/README.md`.
- Verify with `just ci`, `admin/prove lean`, `admin/ctgrind`, `admin/ct-sde`, `admin/ct-qemu`, `admin/ct-vartime`, and paired `swole` benchmarks.

## Related

- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - grounds x86_64 Lean ISA semantics for `✓`
- [Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement](/quest/m1/foundations/armpilot-discharge-vg.md) - grounds AArch64 Lean ISA semantics for `✓`
