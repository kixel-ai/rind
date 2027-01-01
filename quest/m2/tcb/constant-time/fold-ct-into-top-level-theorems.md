# [M] Fold constant-time proofs into end-to-end ✓ classification and theorems

## Goal

Fold constant-time guarantees directly into `rind`'s end-to-end `✓` classification (`admin/lean_dependencies.py`, `benchmarks/verified/`, `docs/benchmarks.md`, `ALGORITHMS.md`, and `rind.kixel.me`), retiring the permanent side-by-side split between functional `✓` and `benchmarks/constant-time.toml` (`VISION.md` North Star #1):

1. **Combined end-to-end statement / gate:** For every secret-handling `full` (`✓`) entry in `benchmarks/verified/`, require machine-checked constant-time evidence covering both the assembly leaves (grounded Lean/HOL Light CT theorems from [ground-leakage-observers-and-close-tested-gaps](/quest/m2/tcb/constant-time/ground-leakage-observers-and-close-tested-gaps.md)) and the compiled Rust glue (`admin/ct-binsec` symbolic coverage + `admin/ct-vartime`, or binary-level CT verification once [expand-binary-level-verification](/quest/m4/expand-binary-level-verification.md) lands), while public-only operations (`verify`, `load-spki`) remain explicitly tagged `public`.
2. **Fail-closed red-team tests:** Extend [checkmark-red-team-mutation-suite](/quest/m1/foundations/checkmark-red-team-mutation-suite.md) with negative tests proving a planted secret-dependent branch, memory index, or missing CT theorem strips `✓` automatically.
3. **Unified site & report presentation:** Update `admin/bench-report`, `admin/ledger`, `README.md`, and `site/` so `✓` transparently certifies functional correctness + panic freedom + constant time (disclosing any remaining empirical-Rust-glue boundary honestly in `/foundations` until verified compilation lands).

Non-goals: weakening functional-correctness `✓` or `open_assumptions`, dropping `admin/ct-binsec`/`ctgrind`/`ct-vartime` on Rust glue before binary-level CT proofs cover it, or claiming hardware microarchitectural side-channel immunity beyond the documented DIT/MCDT threat model (`docs/audit/overview.md`).

## Plan

Decided 2027-01-01 (maintainer, `/quest-plan` vision backlog audit): ✅ sequence folding CT into `✓` directly behind [ground-leakage-observers-and-close-tested-gaps](/quest/m2/tcb/constant-time/ground-leakage-observers-and-close-tested-gaps.md) so `✓` only absorbs CT once hot-tier assembly CT proofs are actually grounded and complete.

1. Define the machine-checked CT requirement in `admin/lean_dependencies.py` and `admin/constant_time.py` so every secret-handling `full` entry in `benchmarks/verified/` must reach grounded assembly CT theorems (or carry a footnote / demote to `?` if ungrounded/missing) plus verified Rust-glue CT coverage.
2. Add red-team mutation tests proving an unverified secret-handling routine or planted secret-dependent branch loses `✓`.
3. Consolidate `benchmarks/constant-time.toml` and update `docs/benchmarks.md`, `ALGORITHMS.md`, `proofs/docs/trust-base.md`, and `site/`, verifying with `just prove lean --changed`, `admin/bench-report check`, `admin/ledger check`, and `just ci`.

## Hosts

- linux - runs `admin/lean_dependencies.py`, `admin/bench-report`, `site/`, and `just ci`

## Required

- [Ground leakage observers and close hot-tier tested-only constant-time gaps](/quest/m2/tcb/constant-time/ground-leakage-observers-and-close-tested-gaps.md) - establishes grounded leakage observers and hot-tier assembly CT proofs before folding CT into `✓`

## Related

- [Add end-to-end ✓ red-team mutation tests](/quest/m1/foundations/checkmark-red-team-mutation-suite.md) - red-team suite extended with CT-stripping mutations
- [Expand binary-level machine-code verification beyond Linux ELF drop glue](/quest/m4/expand-binary-level-verification.md) - shrinks remaining Rust/LLVM CT trust at the machine-code level
