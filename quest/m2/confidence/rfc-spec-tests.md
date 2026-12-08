# [M] admin/spec-tests covers RFC 6979, RFC 9381, RFC 9497, and RFC 9591

## Goal

`admin/spec-tests` and `proofs/Rind/SpecTest/Server.lean` test rind's Lean specifications for RFC 6979 (ECDSA deterministic nonces), RFC 9381 (ECVRF), RFC 9497 (OPRF and VOPRF), and RFC 9591 (FROST) against their published test vectors and randomized cross-checks against `rind`, removing the four-RFC exception from `proofs/README.md`'s TCB & Axiom Ledger.

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`): ✅ add executable Lean spec-tests for the four remaining untested RFC specifications (`proofs/README.md` TCB table row for transliterated specs) as an independently landable quest beside wiring `spec-server` into `fuzz/` (rejected: leaving the four RFC specs vector-untested in Lean; dropping).

- **Expose executable spec endpoints in `proofs/Rind/SpecTest/`:** Add `SpecTest` modules and `Server.lean` handlers for `Rind/Rfc6979.lean`, `Rind/Vrf.lean`, `Rind/Oprf.lean` / `Rind/OprfSuites.lean`, and `Rind/Frost.lean` (keeping every test handler executable without adding axioms or `unsafe` to proven modules).
- **Wire vectors and randomized checks in `admin/spec-tests`:** Run the official RFC 6979, RFC 9381, RFC 9497, and RFC 9591 vectors already synced under `rind/`'s vector tree through `spec-server`, plus randomized differential cases against `rind`, failing on any mismatch.
- **Update ledger and CI:** Update `proofs/README.md`'s TCB table so every transliterated spec in `proofs/` is backed by `admin/spec-tests`, and confirm `admin/prove spec-tests` stays well within `prove.yml`'s time budget.

## Related

- [Compiled Lean spec-server runs as a differential fuzzer oracle](/quest/m2/confidence/lean-spec-fuzzer.md) - reuses `Server.lean`'s handlers, including these four RFCs, as a fuzzing oracle
- [Regroup spec-tests](/quest/m2/confidence/spec-tests-regroup.md) - shares `admin/spec-tests` harness structure
