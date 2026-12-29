# [S] Move i686-windows to weekly and cut redundant work in nightly check.yml

## Goal

Stop burning hosted Windows minutes on portable-only `i686-windows` every night (26–39 min/night) by moving it to the `weekly` tier in `.github/workflows/build.yml` (preserving weekly and release-gate coverage), and profile and eliminate cache misses, redundant compilations, or duplicated coverage in `.github/workflows/check.yml` (`check / Check`, currently 21–41 min/night on `azure-x64`) without weakening nightly verification or test coverage.

Non-goals: moving `windows-11-arm`, `windows-latest`, or `macos-latest` off nightly, weakening release-gate (`tier: full`) coverage, removing `quest.toml` tasks from nightly without proving they are already covered or cached, or duplicating [right-size-pr-tasks-and-test-scope](/quest/m0/ci-speed/right-size-pr-tasks-and-test-scope.md).

## Plan

Decided 2026-12-28 (maintainer, `/quest-plan`):
- ✅ Move portable-only `i686-windows` from `nightly` to `weekly` in `.github/workflows/build.yml`, and profile & fix cache misses / duplicate work in nightly `check.yml` (rejected: also moving `windows-11-arm` and `macos-latest` to weekly; leaving `i686-windows` on nightly).

Evidence (Dec 27–28 nightly runs `52407705545` and `52152563494`):
- `build / i686-windows`: `26.4m` and `38.8m` every night on `windows-latest`. `i686-pc-windows-msvc` runs the `portable` backend with 32-bit public-key limbs (no custom assembly). On `nightly`, 64-bit Windows is covered by `windows-latest`, 64-bit portable + 32-bit Poly1305 are covered by `portable` (`sh/portable.sh`, `4m`), and 32-bit public-key portable code is covered by `wasm` (without `aws-lc-rs` differential tests); moving `i686-windows` to `weekly` retains full 32-bit `aws-lc-rs` differential coverage on weekly and release gates (and optionally `sh/portable.sh` can run 32-bit public-key differential tests natively on x86_64 Linux if cheap).
- `check / Check`: `21.0m` and `40.6m` every night on `azure-x64` (`quest test --tier nightly --all`), despite having `public-async`'s local `mbx` store and Kixel Quest's remote task cache.

1. **Move `i686-windows` to `weekly`:**
   - Change `i686-windows`'s `if:` in `.github/workflows/build.yml` from `inputs.tier != 'weekly'` to `inputs.tier != 'nightly'` (matching `musl`, `ios`, and `android`; `tier: full` dispatches and release gates continue to run it).
   - Update `sh/test_nightly.py` and any comments/docs naming nightly vs weekly `build.yml` legs.
2. **Profile and speed up `check / Check` (`check.yml`):**
   - Inspect recent nightly `check / Check` logs (`gh api repos/kixel-ai/rind/actions/runs/<id>/logs > run.zip`, never per-job `--log`) and its `Cache layers` summary to rank per-task durations and identify why `mbx` or `quest` task-cache hits are missed or why slow tasks rebuild unnecessarily on `azure-x64`.
   - Fix the measured root causes (e.g., unstable `quest.toml` task inputs busting the remote task cache, tasks bypassing `mbx` via custom `CARGO_TARGET_DIR`/flags, or genuine duplication with unscoped `build.yml` steps on the same target). Never treat `queue-build.yml` (diff-scoped `pr` tier) as full-tree coverage, and **keep x86_64 Linux debug tests, doc tests, and assembly ABI checks in `check.yml`** since `build.yml`'s `ubuntu-latest` row explicitly skips those three steps.
   - Verify with `sh/test_nightly.py`, `sh/test_affected.py`, `just check`, and a `workflow_dispatch` or local timed run of `quest test --tier nightly --all` recording before/after per-task wall time and cache hit rates.

## Hosts

- x86_64 - profiles and verifies `quest test --tier nightly --all` on `azure-x64`

## Related

- [Speed up post-ci-diet CI, caching, and merge-queue tail latency](/quest/m0/ci-speed/README.md) - parent CI speedup epic
- [Run the ledger and bench self-tests on fixtures alone](/quest/m0/ci-speed/right-size-pr-tasks-and-test-scope.md) - complementary PR task-scope cleanup
- [Cut non-proof scheduled CI minutes in half without losing crypto or CT signal](/quest/m0/ci-diet/README.md) - complementary scheduled CI diet
