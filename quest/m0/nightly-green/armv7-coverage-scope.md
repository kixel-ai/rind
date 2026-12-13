# [S] Scope armv7 coverage reruns to the code each tier exercises

## Goal

`.github/workflows/coverage.yml`'s `measure (ubuntu-24.04-arm, armv7)` job finishes reliably well within its `timeout 2h` per-tier limit without losing merged function, region, or branch coverage, by scoping `admin/coverage armv7`'s secondary tiers (`cortex_a15` under QEMU and `no_neon`) to only the primitives and adapters whose code path changes on those tiers.

Non-goals: dropping `armv7` from the five-tier coverage gate, removing any test from the primary native `crypto` pass, or masking the timeout by raising `timeout 2h`.

## Plan

Planned 2026-12-12 (maintainer, `/quest-plan`): ✅ scope `admin/coverage armv7` like [x86-coverage-scope](/quest/m0/nightly-green/x86-coverage-scope.md) (rejected: dropping). Observed failing on [run 48956614985](https://github.com/kixel-ai/rind/actions/runs/48956614985): after the native `crypto` pass took ~75 minutes, the `cortex_a15` QEMU pass hit `timeout 2h` (`exit 124`) inside `p521` tests, causing `gate` to be skipped.

- Keep the complete native `crypto` workspace pass in `admin/coverage:125`.
- For `cortex_a15` (QEMU) and `no_neon` (`RIND_CPU_DISABLE_neon=1`), map which `rind` primitives and adapters actually change dispatch on ARMv7 between `crypto`, `cortex_a15`, and `no_neon` (for example AES, GHASH, ChaCha20, Poly1305, SHA-1/256/512, Keccak, and ARMv7 Montgomery multiplication — skipping unchanged generic/portable suites such as `p521`, ML-KEM, ML-DSA, and SLH-DSA on the secondary passes).
- Compare merged function, region, and branch coverage on the same commit against an unscoped three-tier `admin/coverage armv7` run (and run `admin/coverage-gate check` with the other four tiers) to confirm zero coverage drops.
- Record before-and-after wall time for `measure (ubuntu-24.04-arm, armv7)` in the PR body.

## Hosts

- linux - `admin/coverage armv7` runs on Linux with the coverage dev shell and QEMU/AArch32 execution

## Related

- [Scope x86 coverage reruns to the code each CPU mask exercises](/quest/m0/nightly-green/x86-coverage-scope.md) - sibling x86_64 coverage scoping quest
- [The nightly coverage gate passes, and stops failing on drift alone](/quest/m0/coverage-gate-baseline.md) - separate baseline-drift issue in the `gate` job
