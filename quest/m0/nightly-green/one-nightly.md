# [L] One batched nightly entry point runs every scheduled suite

## Goal

One workflow, `.github/workflows/nightly.yml`, is the only scheduled entry point for rind's suites on `main`. Every 6 hours it starts a batch if `main` gained commits since the last batch that ran suites, and the batch runs each suite once on `main`'s head. Batches coalesce: at most one runs and one waits, a newer tick replaces a waiting one, and nothing cancels a running batch. No suite runs on a push to `main` any more, `prove` included. The suites stay dispatchable on branches as today. A red batch alerts once, naming the commit range it covered, and blocks releases until a later batch passes.

Non-goals: changing what any suite checks, the merge queue, or how agents dispatch suites on branches (`sh/select-jobs.sh`).

## Plan

Planned 2026-11-30 (`/quest-plan`, unattended) from the maintainer's decisions that day in a cross-repo CI planning session in kixel-ai/dotfiles: ✅ heavy suites run on `main` every 6 hours whenever `main` changed, in coalesced batches; ✅ a red nightly task blocks releases until it is fixed, with no quarantine list. These supersede two older plans where they differ, and the PR notes both:

- The [ci-speed epic](/quest/m0/ci-speed/README.md)'s 2026-11-21 "nightly/weekly batching" and its 2026-11-24 rule that "a push to main checks those [proofs] whose keys main has not passed".
- [kixel-ai/rind#1167](https://github.com/kixel-ai/rind/pull/1167) (open, finishing `merge-gate-batching`), which adds a coalesced `push` trigger to `check.yml`. Its `Base` job, which finds the last passing run's head, is the right guard for "main changed" here; reuse it, and make the push trigger a 6-hour batch instead, whichever lands second.

Today (from `.github/workflows/*.yml` and the scheduled runs on `main`, 2026-11-23 to 2026-11-30; job-minutes are each workflow's latest scheduled run):

- 18 cron workflows. Daily: `build` (about 1,120 job-min), `prove` (470), `coverage` (270), `python` (50), `sanitizers` (45), `Check` (21), `dart-libraries` (19), `quality lints` (10), `openssl-libraries` (8), `regenerate` (2), about 2,000 job-min a day, all at 15:23 or 18:00 to 18:50 UTC. Weekly: `fuzz` (1,510), `ctgrind` (1,030), `miri` (620), `bench` (280), `timing` (200), `x86-cpu` (155), `ESP32-S3 SHA-256 layout` (1), `Scorecard` (1), about 3,800 job-min a week.
- `prove.yml` also runs on every push to `main` touching its paths, about 188 runs a week at about 178 job-min each (about 33,000 job-min a week), checking only the keys `main` lacks. A release waits for that push run on its commit (`release.yml`'s Proofs job, `sh/release-proved.sh`).
- Agents dispatch `prove`, `bench`, `ctgrind`, `fuzz` and `miri` on `quest/*` branches with `jobs`/`benchmarks`/`targets` inputs. That stays.
- `alert.yml` matches each scheduled workflow by `name:`; `sh/alert.sh check` enforces the list. `sh/release-check.sh` dispatches every workflow with an `on.schedule` on the release PR.

Trigger changes, the plan:

- Add `nightly.yml` with `schedule: "0 */6 * * *"` and `workflow_dispatch`. Kixel Quest's coalesced nightly ([kixel-ai/quest's nightly-release](https://github.com/kixel-ai/quest/blob/main/quest/m1/ci/nightly-release.md)) will dispatch it later, and `sh/release-check.sh` dispatches it on the release PR, so a batch is marked by an input (for example `batch: true`, set by the schedule's path and by Kixel Quest's dispatch), not by `github.event_name`.
- The "main changed" guard applies only to a scheduled tick on `main`, per cadence tier. It compares `main`'s head with the head the tier's suites last ran on, from the Actions API, and starts that tier only when they differ. So a weekly tier that falls due while `main` is idle still runs, once, on the first tick after it is due whose head it has not checked, and the 6-hour tier starts no suite when `main` is unchanged. A no-op tick never reports green over a standing red: when that last batch failed, the tick fails too, linking it, and alerting skips it, so the red batch alerts once. A dispatch, manual or release-check, always runs every suite it names, on its own ref.
- The concurrency group is keyed on the ref (`nightly-${{ github.ref }}`) without `cancel-in-progress`, which gives GitHub's one-running, one-pending coalescing per ref, so a release PR's dispatch and `main`'s ticks never displace each other.
- Each suite becomes a reusable workflow (`on: workflow_call`, keeping `workflow_dispatch`, losing `schedule`), and `nightly.yml` calls it. `dart-libraries`, `openssl-libraries` and `python` already take `workflow_call`. A suite's own `concurrency` with `cancel-in-progress: true` keyed on `github.ref` would let one batch cancel another's suite midway: key it so a called run never shares a group with another batch's, as `prove.yml` already guarantees for its runs on `main`.
- A called workflow's runs are listed under the caller, so every lookup of a suite's past runs by workflow file must read `nightly.yml`'s runs instead (or both, until the old runs' artifacts expire): `bench.yml`'s previous-run download (`gh run list --workflow bench.yml --event schedule`), `admin/bench-report`'s `weekly` (the same query, which writes BENCHMARKS.md's CPU tiers, and whose `--limit 20` covers only five days of 6-hour batches, so it must select the runs that uploaded `bench-*` artifacts rather than the latest 20), and `sh/fuzz-corpus.sh`'s corpus restore (`actions/workflows/fuzz.yml/runs`). `bench`'s gate (`if: github.event_name == 'schedule'`) keys on the batch input, and its comparison stays between consecutive bench runs on `main`, whatever the batch cadence.
- Drop `prove.yml`'s `push` trigger. Every batch runs `prove` as the nightly does today, checking every proof without reading the key cache and saving each passing key, so a stale or planted entry never hides a failure. That is up to about 1,900 job-min a day at four batches, against about 4,800 a day of push runs today.
- `release.yml` runs on most pushes to `main` (`rind*/**`), so its Proofs job must not prove on each of them. It calls `prove.yml` only when `sh/release.sh`'s range holds a release-plz commit, once per such commit, passing the commit as a new `ref` input that every prove checkout uses, in today's push mode (look each key up, check and save what `main` lacks). `sh/release-proved.sh`'s wait for a push run goes. A release still publishes only after its own commit's proofs passed.
- A red batch blocks releases, as decided: before publishing, `release.yml` fails unless every suite's latest run on `main` passed, naming each red one. It reads each suite's own latest result across batches, so a passing 6-hour batch never clears a weekly suite that is still red. If [release-gate](/quest/m1/release-gate.md) lands first, its release check takes this rule instead.
- `Scorecard` keeps its own workflow and weekly cron. It scores the repository rather than testing a commit, it also runs on `branch_protection_rule`, and `ossf/scorecard-action` verifies the publishing workflow's contents through its OIDC token, so calling it from another workflow risks its published score.
- `alert.yml` lists `nightly` (plus `Scorecard`, `Release`, `Dart release`, `Site deploy`), and `sh/alert.sh check` with it. Its event filter (`schedule`, `push`, `branch_protection_rule`) also admits a batch dispatched by Kixel Quest, keyed on the batch input or the dispatching actor, but not a manual or release-check dispatch, whose dispatcher is watching. [retire-alert-workflow](/quest/m3/retire-alert-workflow.md)'s Kixel Quest replacement must cover the same category. A batch's alert names the range from the previous batch's head to its own, since per-commit blame from push-triggered `prove` goes away.
- `sh/release-check.sh` dispatches `nightly.yml` once on the release PR with every suite, passing its `bench` and `dart-libraries` exclusions as inputs. Update TESTING.md, CONTRIBUTING.md and the workflows' header comments that say "nightly", "daily" or "on a push to main".

Validation: dispatch `nightly.yml` on `main` after it lands and confirm each suite ran once. Confirm that a tick with no new commits started no suite and failed while the last batch was red, and that two ticks during a running batch left one waiting. Confirm that a dispatch on a branch ran every suite while a `main` batch was running, and that `bench`'s gate and the fuzz corpus restore read the previous batch's artifacts. Check that `sh/release-check.sh --check` and `sh/alert.sh check` pass.

## Waiting

- Maintainer: rind's weekly suites (`fuzz`, `ctgrind`, `miri`, `bench`, `timing`, `x86-cpu`, `ESP32-S3 SHA-256 layout`), about 3,800 job-min a week today, are heavy too. Your 2026-11-30 decision runs heavy suites every 6 hours when `main` changed, while the ci-speed epic decided on 2026-11-12 and 2026-11-18 to keep x86-cpu's SDE tiers and the other heavy x86 suites weekly so they fit the hosted runners. How often should they run once `nightly.yml` is the one entry point?
  - Weekly, from `nightly.yml` (Recommended) - the first batch at least 7 days after the last weekly run also calls them, so every suite shares one trigger, one coalescing rule and one alert, at today's cost
  - Every batch - finds their breaks within hours instead of up to a week, at about 3,500 job-min a batch (up to about 14,000 a day), several times what saturated the org's hosted runners in November
  - Their own weekly crons - leaves seven cron workflows outside the entry point, so the consolidation stays partial

## Related

- [release-gate](/quest/m1/release-gate.md) - plans a release check that calls the scheduled workflows; it can call `nightly.yml` instead
- [retire-alert-workflow](/quest/m3/retire-alert-workflow.md) - replaces `alert.yml`, whose list this quest edits
- [lean-runner-memory](/quest/m0/lean-runner-memory.md) - fixes the `lean` job each batch runs, and verifies `prove`'s push-only `Key` step, which moves into the release's call
