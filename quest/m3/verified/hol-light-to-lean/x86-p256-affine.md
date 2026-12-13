# [L] Prove x86_64 P-256 mixed addition in Lean

## Goal

Port `ecp_nistz256_point_add_affine` and `ecp_nistz256_point_add_affinex` to Lean after the [scalar Montgomery port](https://github.com/kixel-ai/rind/pull/1967). Prove functional correctness and constant time for both emitted routines.

## Plan

Decided 2026-12-13 (afk, /quest-afk): Apply the pre-start contract refinements within the approved split.

- Extend RindIsa layout, `Proven` and `rind-asm` for local subroutines. Preserve aws-lc's bytes, aligned helper returns, rel32 calls, static relocations and Apple section layout. Check every helper in Cosim, update `AssemblyAxiom.registeredProgram` for the new arity, and register the new transcriptions in `admin/upstream-licenses.toml`.
- Share Armv7's `sum_point` and `mix_point` over `nist.add_val` using Mathlib field arithmetic. Preserve the unequal-points hypothesis including inverse points without requiring curve membership. Preserve both infinity cases.
- Prove each routine with its four helpers. Keep the in-place System V ABI with `rdi = rsi`, 16-byte stack and `POLY` alignment and the 200-byte static in `Proven.statics` and Mach-O checks. Derive the explicit public trace from `rdi`, `rsi`, `rdx`, `rsp` and the `POLY` address through the XMM0 spill and local calls.
- Split Rust dispatch into per-routine `*_call` wrappers carrying `HaveBmi2Adx` on the accelerated path. Check wrapper generation and the x86-only dispatch model, and thread `Runs` through the mixed-addition, base multiplication and key-check proofs.
- Once both Lean bindings check, retire the HOL Light artefacts together.
  - Remove the P-256 dispatch case and unused `choice` and `self.dispatch` parser in `admin/hol-axioms`, both TOML entries and the `repeated_pointer` negative test. Regenerate `Generated/S2nNist.lean`.
  - Remove both routines' entries from `proofs/hol-light/objects.txt` and `proofs/hol-light/x86_64/statements.json`, and delete `ecp_nistz256_point_add_affine.ml` and `ecp_nistz256_point_add_affinex.ml` from `proofs/hol-light/x86_64/` with their proof-source records in `admin/upstream-licenses.toml`.
  - Replace the mixed-addition HOL Light attribution in `benchmarks/verified.toml` with Lean attribution for the affected x86_64 P-256 ECDH, ECDSA and VRF entries, then regenerate the benchmark report.
