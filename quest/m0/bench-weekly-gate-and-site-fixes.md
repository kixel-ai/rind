# [S] Fix /benchmarks CPU-tiers regression, retired-tier weekly gate, bench-native cache, and runner pin

## Goal

Fix the live site regression and remaining weekly benchmark workflow bugs introduced or exposed around [#3117](https://github.com/kixel-ai/rind/pull/3117) and [#3127](https://github.com/kixel-ai/rind/pull/3127) before the next scheduled weekly `bench.yml` run:

1. Extend [#3186](https://github.com/kixel-ai/rind/pull/3186) (`RETIRED_ROWS`, which closed [#3149](https://github.com/kixel-ai/rind/issues/3149) for retired `argon2id-` and `slhdsa-` rows) so `admin/bench-report gate` also skips retired tiers (such as `armv7-unknown-linux-gnueabihf` after [drop-armv7-asm-and-proofs](/quest/m0/scope-diet/drop-armv7-asm-and-proofs.md)) in the previous scheduled run's artifacts instead of failing.
2. Fix the `/benchmarks` and `/benchmarks.md` site regression from [#3117](https://github.com/kixel-ai/rind/pull/3117) (carried into `benchmarks/tiers-intro.md` by [#3172](https://github.com/kixel-ai/rind/pull/3172)): restore the per-tier CPU feature-denial descriptions in `benchmarks/tiers-intro.md` / `site/src/lib/benchmarks.ts` (`tierMarkdown`), which currently renders only the runner-routing paragraph (`"The run below lists the CPUs actually measured."`) while the actual tier feature-denial descriptions sit only in `admin/bench-report:4016-4029`.
3. Add `"devShells.bench-native"` to `quest.toml`'s `[repo].cache` so `aarch64-linux` and `x86_64-linux` `bench-native` closures (including `swole`) are pre-cached on `nix.kixel.quest`, pin `bench.yml`'s self-hosted x86_64 rows to `["self-hosted", "public-async", "azure-x64"]` (matching `prove.yml:572` and excluding hybrid Arrow Lake `desktop`), and export `devShells.bench-native` once per self-hosted job via `sh/export-dev-shell.sh` instead of re-entering Nix via `sh/bench-shell.sh` on every step.
4. Harden `.github/actions/cargo-tool/action.yml:24` so if `ImageOS` is unset on a GitHub-hosted `ubuntu-24.04-arm` image, it falls back to an image/glibc-specific identifier (e.g. `ID` and `VERSION_ID` from `/etc/os-release`) rather than aborting on `${ImageOS:?}` or sharing a bare `$RUNNER_OS` cache key across incompatible glibc versions.

Non-goals: supporting `swole` bench report schema v6 (tracked separately in [upgrade-swole-v6](/quest/m5/upgrade-swole-v6.md)), re-running or refreshing published benchmark data ([bench-report-refresh](/quest/m5/bench-report-refresh.md)), or observing multi-run weekly repeatability ([azure-bench-workflow](/quest/m5/azure-bench-workflow.md)).

## Plan

Decided 2026-12-29 (maintainer, `/quest-plan` 24h PR audit; updated after [#3186](https://github.com/kixel-ai/rind/pull/3186) landed `RETIRED_ROWS` for [#3149](https://github.com/kixel-ai/rind/issues/3149)): ✅ bundle the retired-tier gate hardening, [#3117](https://github.com/kixel-ai/rind/pull/3117) site/cache/runner fixes, and [#3127](https://github.com/kixel-ai/rind/pull/3127) `cargo-tool` fallback into one focused `m0` quest (rejected: deferring the site and runner fixes out of `m0`).

Implementation steps:

1. **Tolerate retired tiers in previous weekly gate artifacts (`admin/bench-report`, `admin/bench-report-test`):**
   - In `admin/bench-report` (where `gate` loads `--previous` artifacts via `gaps_of({}, run_tiers(directory))` -> `tier_name`), allow unknown/retired tiers (e.g. `armv7-unknown-linux-gnueabihf` after `drop-armv7-asm-and-proofs`) in the *previous* baseline artifact to be skipped rather than calling `fail()`, while keeping strict unknown-tier rejection on the *current* run's artifacts (preserving `#3186`'s `RETIRED_ROWS` handling for retired benchmark rows).
   - Add a regression test in `admin/bench-report-test` passing a `--previous` fixture containing a retired `armv7-unknown-linux-gnueabihf` tier alongside current tiers, confirming `gate` passes while an unknown tier in the *current* run still fails.
2. **Restore CPU-tier feature descriptions on the website (`benchmarks/tiers-intro.md`, `admin/bench-report`, `site/src/lib/benchmarks.ts`, `site/src/lib/benchmarks.test.ts`):**
   - Move the per-tier CPU feature-denial paragraph from `admin/bench-report:4016-4029` into `benchmarks/tiers-intro.md` (or emit it via `--site` / `site/src/lib/benchmarks.ts:366-368`, keeping `admin/bench-report` and `/benchmarks` single-sourced without duplicating prose) and remove the dangling `"The run below lists the CPUs actually measured."` sentence from `tierMarkdown`.
   - Add a site test asserting `tierMarkdown` includes the tier feature descriptions (e.g. `no AVX-512`, `no SHA-3`, `portable`) and does not leave a dangling `"The run below"` pointer on `/benchmarks`.
3. **Cache `bench-native`, pin `azure-x64`, and export dev shell once (`quest.toml`, `.github/workflows/bench.yml`, `sh/bench-shell.sh`, `.github/actions/cargo-tool/action.yml`):**
   - Add `"devShells.bench-native"` to `quest.toml:16-28` (`[repo].cache`).
   - Update `.github/workflows/bench.yml:195` from `["self-hosted", "public-async"]` to `["self-hosted", "public-async", "azure-x64"]` so weekly x86_64 rows never land on hybrid `desktop` (`benchmarks/gaps.toml` scopes 7 hardware exemptions specifically to `desktop`).
   - In `.github/workflows/bench.yml`, export `.#bench-native` once per self-hosted job via `sh/export-dev-shell.sh` (`if: runner.environment == 'self-hosted'`) and remove `sh/bench-shell.sh` if no callers remain.
   - Update `.github/actions/cargo-tool/action.yml:24` so when `ImageOS` is unset it falls back to an image-specific OS/glibc tag derived from `/etc/os-release` (`ID` and `VERSION_ID`, matching `.github/actions/cargo-tool/action.yml:15`'s glibc-compatibility invariant) rather than bare `$RUNNER_OS`.
4. **Validate:**
   - Run `admin/bench-report-test`, site `bun test` and build/link checks, and `just ci`.

## Related

- [Verify weekly benchmark repeatability on the async runners](/quest/m5/azure-bench-workflow.md) - unblocked for clean x86_64 repeatability once the `azure-x64` pin and retired-tier gate hardening land
- [Upgrade swole to 0.4+ and support bench report schema v6](/quest/m5/upgrade-swole-v6.md) - separate schema v6 and `swole` 0.4+ upgrade
