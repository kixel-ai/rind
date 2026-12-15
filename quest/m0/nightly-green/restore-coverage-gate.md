# [M] Restore the five-tier coverage gate on main

## Goal

Restore `.github/workflows/coverage.yml`'s five-tier coverage gate to green on `main` by adding tests for reachable ECDSA `Clone` implementations (`VerifyingKey::clone`, `Key::clone`, `EcdsaVerifier::clone`), `ZeroableBox::clone`, and per-file coverage gaps, handling compile-time `const fn ecdsa_signing`, and updating `admin/coverage.baseline` only for verified unavoidable or target-only deltas across all five tiers.

Non-goals: weakening `admin/coverage-gate`, skipping any of the five tiers, or changing `coverage.yml`'s ARMv7 runtime structure.

## Plan

- Reproduce the baseline failure from unscoped control run [49431562809](https://github.com/kixel-ai/rind/actions/runs/49431562809/job/152212727269) (`gh run download 49431562809 -p 'coverage-*' -D .tmp/control && admin/coverage-gate check .tmp/control/*/*.json`).
- Add unit tests exercising independent use and drop of cloned values for reachable `Clone` implementations: `VerifyingKey::clone` (`rind/src/high/ecdsa.rs`), `Key::clone` and `EcdsaVerifier::clone` (`rind/src/high/signature/ecdsa.rs`), and `ZeroableBox::clone` (`rind/src/low/generic/zeroise.rs`).
- Handle `const fn ecdsa_signing` (`rind/src/high/signature/ecdsa.rs:498`): because it is evaluated only in `static` initializers at compile time, ordinary runtime ECDSA sign/verify tests do not execute it. Either call `ecdsa_signing` in a runtime unit test (exercising the returned `SigningAlgorithm` to sign and verify, with an altered-message negative control) or allowlist it in `admin/coverage.allow` with its compile-time rationale if runtime coverage is not meaningful, verifying under `cargo llvm-cov`.
- Audit each of the 11 files above baseline individually (including Argon2, HPKE, PKCS#1, BLAKE2b, and P-384/P-521): add tests for reachable paths first, verify remaining differences against a fresh full five-tier `coverage.yml` dispatch on the branch, and update `admin/coverage.baseline` only for confirmed unavoidable or target-only deltas.
- Coordinate with open PR [kixel-ai/rind#2045](https://github.com/kixel-ai/rind/pull/2045) ([extract-rind-tests-and-oracles](/quest/m0/dev-speed/extract-rind-tests-and-oracles.md)) if adding integration tests so new tests land in the right package.

## Closes

- [#2023](https://github.com/kixel-ai/rind/issues/2023)

## Related

- [A failing nightly coverage gate lists the PRs that may have lost coverage](/quest/m2/confidence/coverage-gate-blame.md) - separate blame-attribution work for future regressions
- [Extract integration tests and differential oracles into rind-tests](/quest/m0/dev-speed/extract-rind-tests-and-oracles.md) - moves public-API integration tests out of `rind`
