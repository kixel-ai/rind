# [S] Bound HOL Light worker count against aggregate public-async memory

## Goal

Overlapping `push`-to-`main` runs and concurrent `hol-light-{x86_64,aarch64,armv7}` architecture jobs of `.github/workflows/prove.yml` never flood `[self-hosted, public-async]` runners with unbounded OCaml HOL Light workers (`$(nproc)` = 64), never cancel pending `main` commits, and never burn per-job `timeout-minutes` waiting behind a serializing lock: `RIND_PROVE_HOL_JOBS` is bounded against an aggregate `async.slice` memory budget across concurrent runner slots and architecture jobs so all three architecture jobs keep running in parallel within their measured timeouts while preventing multi-gigabyte zram swap thrashing.

Non-goals: adding a GitHub Actions `concurrency` group (GitHub cancels the second pending run when a third arrives even with `cancel-in-progress: false`, breaking `sh/release-proved.sh:26-29`), adding a single-slot or Lean-shared runner-side `flock` that serializes `hol-light-aarch64` behind `hol-light-x86_64` or Lean and trips its 40-minute timeout, dropping per-commit verdict attribution on `main`, or changing hosted runner sizing.

## Plan

Decided 2026-12-14 (maintainer, `/quest-plan` + `/quest-advice`): ✅ close [#2032](https://github.com/kixel-ai/rind/issues/2032) by bounding `RIND_PROVE_HOL_JOBS` against an aggregate cgroup/runner memory share across concurrent `hol-light-*` jobs without introducing a GitHub Actions concurrency group or a serializing slice lock (rejected: GitHub Actions `concurrency`, which cancels queued runs on 3+ back-to-back pushes and violates `.github/workflows/prove.yml:274-277` and `sh/release-proved.sh:26-29`; a single-slot per-slice `flock`, which makes `hol-light-aarch64` burn its 40-minute timeout waiting on `hol-light-x86_64` or Lean).

- **Aggregate memory-aware `RIND_PROVE_HOL_JOBS` sizing in `admin/prove` and `.github/workflows/prove.yml`:**
  - Replace the raw `$(nproc)` default for `RIND_PROVE_HOL_JOBS` in `admin/prove` with a memory-bounded default derived from `admin/memory-budget` (accounting for ~2–3 GiB per OCaml `worker.native` process and preserving explicit `RIND_PROVE_HOL_JOBS` overrides).
  - On `[self-hosted, public-async]` `hol-light-{x86_64,aarch64,armv7}` jobs in `.github/workflows/prove.yml`, pass an explicit conservative `RIND_PROVE_HOL_JOBS` (e.g., sizing each job's worker pool against `async.slice`'s 32 GiB `MemoryHigh` divided across the concurrent `public-async` runner slots / 3 concurrent architecture jobs, such as 2–4 workers per job, so even 6 simultaneous `hol-light` jobs stay safely inside the slice cap without serializing or starving any arch job).
  - Verify that `hol-light-{aarch64,x86_64,armv7}` timeouts (`40`/`100`/`75` min, refined by [public-async-canary](/quest/m0/nightly-green/public-async-canary.md)) comfortably cover the bounded worker count on `public-async`.
- **Validation:** verify `actionlint`, `sh/pins.sh`, `admin/memory-budget-test`, and observe overlapping `push` runs on `public-async` confirming zero cancelled runs, zero timeout failures, bounded `RIND_PROVE_HOL_JOBS`, and near-zero swap activity.

## Closes

- [#2032](https://github.com/kixel-ai/rind/issues/2032)

## Related

- [Check the Lean proofs on a self-hosted runner](/quest/m0/nightly-green/prove-lean-time-limit.md) - shares `public-async` `async.slice` capacity
- [Validate prove.yml on public-async](/quest/m0/nightly-green/public-async-canary.md) - measures per-job timeouts on `public-async`
- [Coordinate and resize kernel_replay memory admission across capped Linux cgroups](/quest/m0/proof-speed/kernel-replay-memory-admission.md) - sibling cgroup memory sizing work
