# [M] Decouple spec-server from Mathlib to cut build and spec-test time

## Goal

`Rind.SpecTest.Server` (`spec-server`) builds and links on a cold checkout without fetching, building, or compiling Mathlib or Aeneas—every executable cryptographic specification lives in a Mathlib-free Lean package/layer over `Init`/`Std` (`BitVec`, `ByteArray`, `Nat`) with Mathlib-dependent proof bridges kept in separate modules, and `admin/prove spec-server` bypasses `lean_deps`'s unconditional Mathlib/Aeneas fetch (`admin/prove:1815-1819,1933`)—cutting `.github/workflows/prove.yml`'s `spec-server-build` job from 20–36 minutes to under 2 minutes, reducing `spec-tests` wall time (especially SLH-DSA's 5,200–7,800 CPU-s), and enabling faster local and `spec-fuzz` iteration.

Non-goals: weakening any `spec-tests` vector or random-test coverage, removing Mathlib from proof modules, or changing any Lean specification's mathematical meaning (every refactored executable definition must remain definitionally or provably equal to the specification stated in `Rind/<Arch>/Axioms.lean`).

## Plan

Decided 2026-12-14 (maintainer, `/quest-plan`): ✅ decouple executable Lean specs and `spec-server` from Mathlib (including `admin/prove`'s cold-checkout `lean_deps` setup) so `spec-server-build` stops fetching and compiling Mathlib to C on every nightly run (rejected: dropping; keeping Mathlib in `spec-server`'s closure behind a C-object cache alone).

- **Audit `Rind.SpecTest.Server`'s import graph:**
  - Trace every edge from `proofs/Rind/SpecTest/Server.lean` into Mathlib and Aeneas (using `lake query` / import graph inspection).
  - Separate executable spec definitions (`Rind.Spec.*`, `Rind.Core`, `Rind.HashSpec`, etc.) from Mathlib-only proof lemmas (`ZMod`, `Finset`, algebraic group laws, `ring`/`omega` helpers), moving the Mathlib lemmas into sibling `*Proof.lean` / `*Mathlib.lean` modules that import the Mathlib-free spec.
  - Replace lightweight Mathlib utilities used inside executable specs (e.g., `List` helpers, modular exponentiation, small prime-field arithmetic over `Nat`/`BitVec`) with pure `Init`/`Std` implementations and prove equivalence in the Mathlib bridge modules.
- **Decouple `admin/prove spec-server` from `lean_deps` (`admin/prove:1815-1819,1933`):**
  - Separate `spec-server` into a standalone Lake package or Lake workspace target that does not require `aeneas`/`Mathlib` in its dependency graph, and skip `lean_deps`'s Mathlib/Aeneas fetch/build during `admin/prove spec-server` so a truly cold checkout builds `spec-server` with zero Mathlib download or C compilation.
- **Optimize SLH-DSA hot loop in `spec-server` without breaking soundness:**
  - Profile `slhdsa-shake-256f` (currently 780–1,140 s) after removing Mathlib overhead; apply pure Lean data-structure wins (`ByteArray`/`UInt64` unboxed loops or kernel-checked `@[csimp]` theorems pinned in `admin/ledger` following `Rind/SpecTest/Keccak.lean`'s pattern) so `spec-tests` fits comfortably in one fast job or far shorter wall time.
- **Guard against regression:**
  - Add a CI check (in `admin/prove spec-server` or `admin/ledger`) asserting `Rind.SpecTest.Server`'s transitive imports contain zero `Mathlib.*` modules.
- **Validation:** measure a truly cold `admin/prove spec-server` wall time (target <2 min vs 20–36 min baseline) and `SPEC_TESTS_FULL=1 admin/prove spec-tests` wall time, confirm `admin/spec-tests/check-core-models coverage` and all `Rind` proofs still pass unchanged.

## Related

- [Proof checks run fast on pushes and dev, with strict full verification on release gates](/quest/m0/proof-speed/README.md) - overarching proof speed epic
- [Compiled .olean and ledger checks audit compiler overrides and kernel bypasses](/quest/m1/olean-tcb-audit.md) - governs any `@[csimp]` additions in `Rind/SpecTest/`
