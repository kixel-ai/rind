# [S] Move scheduled prove.yml runs to Sunday-only

## Goal

`.github/workflows/prove.yml` runs on a single weekly Sunday schedule (`0 18 * * 0`) instead of running uncached `bytes`, `hol-light-{x86_64,aarch64,armv7}`, `cosim`, `vg`, `neon`, `spec-server-build`, `spec-tests`, and `model-check` jobs Monday through Saturday on `azure-x64` (`public-async`), cutting Mon–Sat scheduled proof compute to zero without waiting on [one-nightly](/quest/m0/nightly-green/one-nightly.md) while preserving cached `push`-to-`main` checks (`bytes`, `hol-light-*`, `cosim`, and release-push `lean`), full uncached Sunday verification, and full `just release-check` / manual dispatches.

Non-goals: weakening release-gate checks (`sh/release-proved.sh`, `sh/release-check.sh`), removing `push`-to-`main` cached checks, changing `prove.yml`'s `public-async` runner allowlisting, or duplicating [one-nightly](/quest/m0/nightly-green/one-nightly.md)'s cross-workflow batching.

## Plan

Decided 2026-12-18 (maintainer, `/quest-plan`): ✅ move all uncached Mon–Sat `prove.yml` jobs to Sunday-only (`0 18 * * 0`) while keeping push-cached checks, Sunday full runs, and release/manual dispatches (rejected: keeping daily Mon–Sat uncached runs of `bytes`/`hol-light-*`/`vg`/`spec-*` until `one-nightly` unblocks, which burns ~2.5–3 hours of `azure-x64` compute every weekday even when no proof inputs changed).

- In `.github/workflows/prove.yml` (simplifying the two-cron split introduced in [kixel-ai/rind#2224](https://github.com/kixel-ai/rind/pull/2224)):
  - Replace the two cron entries (`0 18 * * 1-6` and `0 18 * * 0`) with a single Sunday entry `- cron: "0 18 * * 0"`.
  - Remove the now-unnecessary `github.event.schedule != '0 18 * * 1-6'` clause from `lean`'s `if:` condition.
  - Refresh the top-of-file and job comments to reflect the weekly Sunday schedule alongside `push`-to-`main` cached checks and dispatches.
- Update `TESTING.md` (Scheduled workflows list and `Strict Lean` summary), `CONTRIBUTING.md`, and `sh/release-proved.sh` comments to state that `prove.yml`'s scheduled run is weekly on Sunday (and update `quest/m0/proof-speed/README.md` if it still refers to daily `prove.yml` nightlies).
- Verify `sh/release-check.sh --check`, `sh/alert.sh check`, `sh/select-jobs.sh --check`, `actionlint`, and `just ci` (`gh`, `testing`, `shell`, `site`, `quest`) all pass.

## Related

- [One batched nightly entry point runs rind's scheduled suites and refreshes main -> stable promotion](/quest/m0/nightly-green/one-nightly.md) - broader cross-workflow 6-hour batching blocked on `kixel-ai/quest`
- [Proof checks run fast on pushes and dev, with strict full verification on release gates](/quest/m0/proof-speed/README.md) - overarching proof speed epic
