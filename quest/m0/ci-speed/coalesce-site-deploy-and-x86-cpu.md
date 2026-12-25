# [S] Coalesce site-deploy.yml metadata deploys and x86-cpu.yml micro-shards

## Goal

Cut `site-deploy.yml` from ~40 deploys/day (`1,242` runs/30d) to ~2–4/day by deploying immediately on `site/**`, `README.md`, `docs/migrating/guide.md`, and Release dispatches while batching proof/benchmark/Cargo metadata refreshes on a 6-hour schedule, and coalesce `x86-cpu.yml`'s 21 micro-shards into 5 duration-balanced jobs to eliminate its 36% `public-async` failure rate and 72h/week queue storm.

Non-goals: dropping any CPU model or SLH-DSA SDE coverage from `x86-cpu.yml`; delaying `site/**` or release deploys on `rind.kixel.me`; duplicating PR #2783's removal of duplicate `Diamond Rapids` and SDE `-p rind -p rind-tests` scoping.

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan` CI & proof-speed audit): ✅ deploy `site-deploy.yml` immediately on `site/**`, `README.md`, `docs/migrating/guide.md`, and Release dispatches, and batch proof/benchmark/Cargo metadata refreshes on a 6-hour schedule (rejected: keeping immediate deploys on every metadata push).

Observed baseline (`v_workflow_jobs`, `ui_ci_runs`):
- `site-deploy.yml` ran `1,242` times in 30d (`~40/day`, `~5–10` hosted h/30d + `1,242` `alert.yml` runs), mostly triggered by `benchmarks/lean-proofs.json`, `admin/lean_foundations.py`, `TESTING.md`, and `*/Cargo.toml`.
- `x86-cpu.yml` had `16` failures / `45` jobs (`36%`) and `71.93` wait-h on `public-async` in 8.5d because 21 tiny matrix shards (including 6 `32s` SLH-DSA shards) flood the 2-runner `kx-async` slot and get caught by `ci-slot` drains.

Implementation guidance:
1. **`.github/workflows/site-deploy.yml:6-56`**:
   - Narrow `on.push.paths` to `site/**`, `.github/workflows/site-deploy.yml`, `README.md`, and `docs/migrating/guide.md` (keeping `workflow_dispatch` which `release.yml` calls on publish).
   - Add `schedule: - cron: "17 */6 * * *"` (offset minute not colliding with `nightly.yml`/`weekly.yml`/`nix-cache.yml`), and optionally skip the `wrangler deploy` step on scheduled ticks if no site-relevant input changed since the last deployed commit (or simply build+deploy on the 4 daily ticks, which costs `<2m/day`).
2. **`.github/workflows/x86-cpu.yml`**:
   - Combine the 6 tiny `32s` `SLH-DSA SHAKE signing` matrix rows into **1** job (`~3.2m` total), and pack the remaining CPU-model SDE rows into **4** duration-balanced shards (matching `t3code/.github/workflows/ci.yml`'s weighted-sharding pattern), cutting 21 jobs -> 5 jobs (16× fewer checkouts, Nix enters, and SDE artifact downloads, and eliminating the `public-async` queue pileup).
   - Ensure `sh/select-jobs.sh` and `sh/test_nightly.py` / `sh/alert.sh check` remain compatible with the coalesced matrix.
3. **Verify**: Run `actionlint`, `zizmor --offline .github`, `sh/alert.sh check`, `sh/test_affected.py`, `sh/test_nightly.py`, `sh/release-check.sh --check`, and `just ci`.

## Related

- [Trim bench.yml legacy tiers, x86-cpu SDE overhead, and PR abi-check scope](/quest/m0/ci-diet/trim-bench-sde-and-pr-abi.md) - removes duplicate `Diamond Rapids` and narrows `x86-cpu` SDE target scope
- [Fix weekly nanoda build and refresh stale ECDSA lean-proofs.json verdicts](/quest/m0/fix-nanoda-and-stale-verdicts.md) - adds non-strict proof-mark integrity check to `site-deploy.yml`
