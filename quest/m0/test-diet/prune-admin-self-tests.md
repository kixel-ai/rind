# [M] Prune cosmetic and boilerplate admin script self-tests

## Goal

Cut ~4,500–6,500 LoC out of `admin/*-test` and `sh/test*` (currently 15,543 LoC across 48 files) by trimming cosmetic formatting assertions in `admin/bench-report-test` and consolidating duplicated synthetic fixture boilerplate across the proof-tooling self-tests — while strictly preserving `admin/ct-vartime-test`, `admin/bench-report-test`'s `Verified` and `Gaps` classes, and every foundation-audit, axiom-allowlist, CODEOWNERS/signing, and security-boundary invariant check.

Non-goals: weakening `admin/ct-vartime-test`, `admin/bench-report-test`'s `Verified` (foundation signatures & unaudited marks) or `Gaps` (benchmark gate math) classes, or any proof-trust / axiom-soundness check.

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan` test/CI audit, refined in review to size `admin/bench-report-test` around its security classes): ✅ prune cosmetic/boilerplate `admin/*-test` suites while keeping foundation-audit and CT-soundness checks (rejected: trimming `admin/bench-report-test` only; keeping all `admin/*-test` files as-is).

Implementation scope:

1. **`admin/bench-report-test` (2,148 LoC → ~1,100–1,300 LoC)**:
   - **Keep intact**: `Verified` (~634 LoC, testing maintainer signatures, unaudited foundations, and stale evidence) and `Gaps` (~323 LoC, testing benchmark gate pass/fail math) plus core `Platform`/`Demote` correctness tests.
   - Delete purely cosmetic assertions in `Render` (~598 LoC) and `Comparison` (~178 LoC) that assert exact SVG tooltips, CSS classes, layout geometry, or Markdown prose formatting.
2. **Proof-tooling & release self-test deduplication**:
   - Audit and factor shared synthetic fixture builders (and delete purely internal helper micro-tests duplicating end-to-end CLI checks) across:
     - `admin/test-hol-axioms` (1,489 LoC)
     - `admin/test-lean-dependencies` (1,201 LoC)
     - `admin/ledger-test` (1,032 LoC)
     - `admin/prove-bytes-test` (804 LoC)
     - `admin/memory-budget-test` (560 LoC)
     - `sh/test-release-attestation.sh` (444 LoC)
   - Preserve every negative test that verifies a broken/untrusted axiom, tampered hash, ungrounded VG/RindIsa foundation, missing release attestation, or broken replay verdict is rejected.
3. **Explicitly keep untouched**: `admin/ct-vartime-test` (643 LoC) — validates static constant-time analysis soundness.
4. Verify every kept script test suite passes via `just ci` and `admin/prove bytes` (which runs `admin/test-hol-axioms`).
