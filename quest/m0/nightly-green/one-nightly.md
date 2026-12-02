# [L] One batched nightly entry point runs rind's scheduled suites and refreshes main -> stable promotion

## Goal

One workflow, `.github/workflows/nightly.yml`, is the only scheduled entry point for rind's suites on `main`, run as `kixel-ai/quest`'s shared warm nightly batch (every 6 hours, scoped to changed inputs, coalesced without cancelling running batches). Every scheduled suite becomes a reusable workflow (`workflow_call`, keeping `workflow_dispatch`) that `nightly.yml` and [release-gate](/quest/m0/release-checks/release-gate.md)'s `release-checks.yml` share. When every release-gating nightly suite passes at `main`'s head and `main` differs from `stable`, `nightly.yml` advances `quest-sync/main-to-stable` and keeps one zero-bump `quest-sync/main-to-stable -> stable` Promotion PR open (or closes a stale one when trees match).

Non-goals: changing what any suite checks; auto-merging `main -> stable` promotions (always manual maintainer merge); the merge queue itself; how agents dispatch suites on branches (`sh/select-jobs.sh`).

## Plan

Decided 2026-11-30 and 2026-12-01 (maintainer, cross-repo CI redesign in [kixel-ai/quest#1158](https://github.com/kixel-ai/quest/pull/1158), superseding closed [kixel-ai/quest#1154](https://github.com/kixel-ai/quest/pull/1154)) and confirmed 2026-12-02 (`/quest-run`, settling [kixel-ai/rind#1384](https://github.com/kixel-ai/rind/issues/1384)):

- ✅ Move to a 6-hour coalesced batch on `main`, scoped to each suite's changed inputs, with weekly suites staying weekly and signal-only (`release_gate = false` for signal-only/interop suites such as `openmls`).
- ✅ Re-plan `one-nightly` and [release-gate](/quest/m0/release-checks/release-gate.md) together as rind's side of `kixel-ai/quest`'s `spike-stable-release-plz.md`: a green batch refreshes one open zero-bump `quest-sync/main-to-stable -> stable` Promotion PR (manual merge only), and `stable`'s merge queue reuses warm task-cache hits from that nightly.

These supersede two older plans where they differ (noted in the PR):
- [ci-speed](/quest/m0/ci-speed/README.md)'s 2026-11-21 nightly/weekly batching and 2026-11-24 push-to-main proof rule.
- [kixel-ai/rind#1167](https://github.com/kixel-ai/rind/pull/1167) (open, `merge-gate-batching`), which adds a coalesced `push` trigger to `check.yml` (`check.yml` becomes a `batch` suite `nightly.yml` calls, whichever lands second).

The plan:

- Add `.github/workflows/nightly.yml` (`schedule: "0 */6 * * *"` and `workflow_dispatch`) calling `kixel-ai/quest`'s shared batch step first. Self-cancel when no `batch`-tier suite's inputs changed since its newest tested run and no `weekly` suite is due; write the batch range (`base..head` and PRs) to the job summary; coalesce with `nightly-${{ github.ref }}` and `cancel-in-progress: false`.
- Tiers:
  - `batch`: `build`, `Check`, `quality lints`, `regenerate`, `sanitizers`, `coverage`, `python`, `dart-libraries`, `openssl-libraries`, and `prove` (keyed `push` mode). Mark interop / signal-only tasks (`openmls`, `dart-libraries`, `coverage` measurement) as non-release-gating so they alert without blocking Promotion PR refreshes.
  - `weekly`: `fuzz`, `ctgrind`, `miri`, `bench`, `timing`, `x86-cpu`, the ESP32 check, and `prove`'s full uncached run (`mode: full`, reading no key cache). A red weekly suite also reruns in the next batch that changes its inputs.
- Make each suite a reusable workflow (`workflow_call`, keeping `workflow_dispatch`, dropping `schedule`) taking its runner class and `ref` as inputs so `release-checks.yml` calls the same workflows on our runners while batches stay on hosted runners. Scope called-workflow concurrency groups by caller and ref so batches and `release-checks.yml` never cancel each other.
- Add `mode` (`push` vs `full`) to `prove.yml` (replacing `github.event_name == 'push'` checks while keeping `push` working until [release-gate](/quest/m0/release-checks/release-gate.md) deletes `prove.yml`'s `push` trigger, `sh/release-proved.sh`, and `just release-check` together), and update `.github/actions/prove/action.yml` to look up any nonempty key.
- Wire the Promotion PR refresh job at the end of `nightly.yml`: once every release-gating suite in the batch passes at `main`'s head (and `stable` exists), check exact tip-tree equality (`main^{tree} == stable^{tree}`) and run the decisive trial merge (`git merge-tree --write-tree stable main` against `stable^{tree}`, with no `git diff --quiet` precheck). If it conflicts or differs, advance `quest-sync/main-to-stable` to the verified green SHA and ensure one open `quest-sync/main-to-stable -> stable` Promotion PR exists (zero version bumps, optional cheap `release-plz` SemVer preview in the PR body); otherwise close any stale open Promotion PR.
- Update past-run artifact lookups (`bench.yml`, `admin/bench-report`'s `weekly`, `sh/fuzz-corpus.sh`) to scan completed `nightly.yml` runs on `main` that uploaded matching artifacts rather than querying retired per-suite cron runs.
- Keep `Scorecard` on its own workflow and weekly cron (its OIDC publishing check requires its own workflow). Update `alert.yml` and `sh/alert.sh check` to post per-suite failures (splitting `prove` and `prove-full`) while ignoring self-cancelled skips. Update `TESTING.md`, `CONTRIBUTING.md`, and workflow headers.

Validation: second scheduled run with `main` unchanged cancels itself; commit touching one suite's inputs runs only that suite; due weekly suite runs on unchanged `main`; two overlapping ticks coalesce; `bench` gate and fuzz corpus restore find prior artifacts; green nightly updates `quest-sync/main-to-stable -> stable` when trees differ and closes a stale Promotion PR when trees match; `sh/alert.sh check` passes.

## Waiting

- kixel-ai/quest: `quest/m0/ci/spike-warm-nightly.md` and `quest/m0/ci/nightly-batch.md` land (`gh api repos/kixel-ai/quest/contents/quest/m0/ci/nightly-batch.md` returns 404), shipping the shared warm batch step and `quest-sync/main-to-stable` Promotion PR refresh helper this workflow calls.

## Related

- [release-gate](/quest/m0/release-checks/release-gate.md) - `release-checks.yml`, `stable` merge queue, and stock `release-plz` on `stable`
- [retire-alert-workflow](/quest/m3/retire-alert-workflow.md) - replaces `alert.yml`
- [lean-runner-memory](/quest/m0/lean-runner-memory.md) - fixes the `lean` job each batch runs
