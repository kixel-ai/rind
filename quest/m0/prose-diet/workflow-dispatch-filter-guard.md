# [S] Require scope filter or explicit all flag on non-main workflow dispatches

## Goal

Reject bare `workflow_dispatch` runs of `bench.yml`, `ctgrind.yml`, `prove.yml`, and `fuzz.yml` on non-`main` branches when their scope filter (`benches`, `jobs`, `targets`) is empty unless `all: true` is explicitly passed—enforcing `AGENTS.md`'s dispatch-scoping rule mechanically so branch dispatches cannot accidentally burn full-matrix runner hours.

Non-goals: changing scheduled (`nightly.yml`, `weekly.yml`) or `main` dispatch behavior, or altering `sh/select-jobs.sh`'s filter syntax.

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` prose-diet audit): ✅ enforce non-`main` dispatch filtering mechanically in `bench.yml`, `ctgrind.yml`, `prove.yml`, and `fuzz.yml` with an explicit `all: true` escape hatch for `sh/release-check.sh` (rejected: keeping dispatch scoping as a prose-only reminder in `AGENTS.md:32` and `CONTRIBUTING.md:346`).

Implementation scope:

1. **Add `all` boolean input & non-`main` guard to `.github/workflows/{bench,ctgrind,prove,fuzz}.yml` (skipping `workflow_call` runs and avoiding `github.event_name` comparisons):**
   - Add `all: { description: 'Run full matrix on a non-main branch (used by release-check)', type: boolean, default: false }` under `on.workflow_dispatch.inputs`.
   - Distinguish `workflow_call` runs from direct `workflow_dispatch` runs so `gh workflow run weekly.yml --ref <branch> -f suite=...` and `gh workflow run nightly.yml --ref <branch> -f suite=prove` keep working whole: `prove.yml` already has required `workflow_call.inputs.mode` (non-empty iff called); for `bench.yml`, `ctgrind.yml`, and `fuzz.yml`, add a `workflow_call`-only `called: { type: boolean, default: true }` input (and pass `with: { called: true }` from `weekly.yml`).
   - Because `bench.yml`, `ctgrind.yml`, and `fuzz.yml` trigger only on `workflow_call` and `workflow_dispatch`, and `prove.yml`'s only other trigger is `push` on `branches: [main]` (`github.ref == 'refs/heads/main'`), express the guard **without** comparing `github.event_name` to `'workflow_dispatch'` or `'schedule'` (which `sh/release-check.sh`'s `partial()` forbids): in each workflow's `select` (or dedicated `guard`) entry job, run when the guard condition triggers and fail fast when `github.ref != 'refs/heads/main'`, the run is not a `workflow_call` (`!inputs.called`, or `inputs.mode == ''` in `prove.yml`), the workflow's filter input (`benches` / `jobs` / `targets`) is empty, and `inputs.all != true`, printing a clear error naming the filter input and `-f all=true`. Ensure downstream jobs include `needs.select.result != 'failure'` (or `needs.guard.result != 'failure'`) so a rejected unfiltered dispatch skips downstream runners even though `inputs.jobs` is empty and `!cancelled()` is true.
   - Keep `main` dispatches, scheduled runs, and `workflow_call` runs working whole without requiring `all: true`.
2. **Update `sh/release-check.sh` and CI lints:**
   - Update `sh/release-check.sh`'s dispatch loop to pass `-f all=true` whenever a dispatched workflow declares `on.workflow_dispatch.inputs.all` (covering `ctgrind.yml`, `prove.yml`, and `fuzz.yml` on release PR branches), and confirm `sh/release-check.sh --check` passes cleanly (`partial()` sees no `event_name` comparison) while still verifying every dispatched workflow runs whole.
   - Extend `sh/select-jobs.sh --check` (run by `quest.toml`'s `gh` task) to verify that every workflow accepting a `jobs`, `benches`, or `targets` dispatch filter enforces the non-`main` empty-filter guard (skipping `workflow_call`), declares `all`, and does not trigger `partial()`.
   - Update/add shell tests in `sh/test-dispatch.sh` or `sh/test_affected.py`.
3. **Verify:** run `just ci` (`gh`, `shell`, `quest`), including `actionlint`, `sh/select-jobs.sh --check`, and `sh/release-check.sh --check`.

## Related

- [Slim root agent prose and fix verified stale doc claims](/quest/m0/prose-diet/core-prose-and-stale-fixes.md) - trims the dispatch-scoping reminder in `AGENTS.md` and `CONTRIBUTING.md`
