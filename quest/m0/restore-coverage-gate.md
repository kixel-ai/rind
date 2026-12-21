# [M] Restore the five-tier coverage gate after new Dec 2026 regressions

## Goal

Fix the live failures in `.github/workflows/coverage.yml`'s merged five-tier `admin/coverage-gate` run (4/4 scheduled runs failed in the week ending 2026-12-21; latest run `50680872418` reports unrun `rind::mid::util::big_endian_slice_to_u64x9` and 7 files above the missed-region/branch baseline), so scheduled `coverage.yml` runs pass reliably on `main` for [nightly-green](/quest/m0/nightly-green/README.md).

Non-goals: weakening or deleting the five-tier coverage ratchet, adding `coverage.yml` to `release-checks.yml` (coverage stays signal-only per `one-nightly.md:24` and `release-checks-speed.md:17`), or re-fixing [kixel-ai/rind#2023](https://github.com/kixel-ai/rind/issues/2023) (already resolved in [kixel-ai/rind#2109](https://github.com/kixel-ai/rind/pull/2109)).

## Plan

Observed 2026-12-21 (`coverage.yml` run [50680872418](https://github.com/kixel-ai/rind/actions/runs/50680872418), 2026-12-20): the merged five-tier `admin/coverage-gate` step (`.github/workflows/coverage.yml:84`) fails with:
- Unrun function: `rind/src/mid/util.rs:77` (`rind::mid::util::big_endian_slice_to_u64x9`).
- Seven files exceeding baseline: `rind/src/high/agreement.rs`, `rind/src/high/asn1.rs`, `rind/src/high/rsa.rs`, `rind/src/mid/mlkem.rs`, `rind/src/mid/mlkem/sample_ntt.rs`, `rind/src/mid/rsa_priv/generate.rs`, and `rind/src/mid/sha3.rs`.

Steps:
- Reproduce against the merged five-tier `admin/coverage-gate` check (not just a single-tier `admin/coverage` run) and inspect the uncovered regions/branches in `big_endian_slice_to_u64x9` and the seven regressed files.
- Delete `big_endian_slice_to_u64x9` if dead code (or add a unit test if reachable), and add targeted unit/integration tests exercising the genuinely uncovered reachable paths in the seven files.
- Only after covering reachable paths (and lowering any files that improved below baseline, as the gate message requests), refresh the baseline file for legitimate structural line-count shifts, documenting every delta in the PR.
- Verify the merged five-tier `admin/coverage-gate` check passes cleanly and `just ci` passes.

## Hosts

- linux - five-tier LLVM coverage (`coverage.yml` / `admin/coverage-gate`) runs on Linux x86_64

## Related

- [rind's scheduled CI on main passes on every run](/quest/m0/nightly-green/README.md) - requires every scheduled suite including `coverage` to pass
- [A failing nightly coverage gate lists the PRs that may have lost coverage](/quest/m2/confidence/coverage-gate-blame.md) - diagnoses future regressions once the gate is green
