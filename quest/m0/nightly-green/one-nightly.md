# [L] One batched nightly entry point runs every scheduled suite

## Goal

One workflow, `.github/workflows/nightly.yml`, is the only scheduled entry point for rind's suites on `main`, run as kixel-ai/quest's shared nightly batch. Every 6 hours it starts. Its batch step cancels its own run when the newest scheduled run that tested something already tested `main`'s head; otherwise the run calls every other scheduled suite as a reusable workflow on that head, so every suite tests the same commit. Runs coalesce: at most one runs and one waits, a newer tick replaces a waiting one, and nothing cancels a running batch. No suite runs on a push to `main` any more, `prove` included. The suites stay dispatchable on branches as today. A red batch alerts once, naming the commit range it covered. Every release path (`release.yml`'s release-plz push and its dispatch, and `dart-release.yml`'s tag push) publishes only a commit of `main` that kixel-ai/quest's nightly-green check passes: `nightly.yml`'s tests ran and passed on exactly that commit.

Non-goals: changing what any suite checks, the merge queue, or how agents dispatch suites on branches (`sh/select-jobs.sh`).

## Plan

Planned 2026-11-30 (`/quest-plan`, unattended) from the maintainer's decisions that day in a cross-repo CI planning session in kixel-ai/dotfiles, and kixel-ai/quest's plan for the shared pieces ([kixel-ai/quest#1150](https://github.com/kixel-ai/quest/pull/1150), `quest/m0/ci/nightly-batch.md`):

- ✅ Every repository moves to the 6-hour cadence now, red nightlies included (rejected: moving rind only once its nightly is green; waiting for Kixel Quest's own coalescing).
- ✅ A red nightly blocks releases until it is fixed, with no quarantine list.
- ✅ Every release path ships only nightly-green `main` commits.

These supersede two older plans where they differ, and the PR notes both:

- The [ci-speed epic](/quest/m0/ci-speed/README.md)'s 2026-11-21 "nightly/weekly batching" and its 2026-11-24 rule that "a push to main checks those [proofs] whose keys main has not passed".
- [kixel-ai/rind#1167](https://github.com/kixel-ai/rind/pull/1167) (open, finishing `merge-gate-batching`), which adds a coalesced `push` trigger to `check.yml`. `check.yml` becomes one of the suites `nightly.yml` calls instead, whichever lands second.

Today (from `.github/workflows/*.yml` and the scheduled runs on `main`, 2026-11-23 to 2026-11-30; job-minutes are each workflow's latest scheduled run):

- 18 cron workflows. Daily: `build` (about 1,120 job-min), `prove` (470), `coverage` (270), `python` (50), `sanitizers` (45), `Check` (21), `dart-libraries` (19), `quality lints` (10), `openssl-libraries` (8), `regenerate` (2), about 2,000 job-min a day, all at 15:23 or 18:00 to 18:50 UTC. Weekly: `fuzz` (1,510), `ctgrind` (1,030), `miri` (620), `bench` (280), `timing` (200), `x86-cpu` (155), `ESP32-S3 SHA-256 layout` (1), `Scorecard` (1), about 3,800 job-min a week.
- `prove.yml` also runs on every push to `main` touching its paths, about 188 runs a week at about 178 job-min each (about 33,000 job-min a week), checking only the keys `main` lacks. A release waits for that push run on its commit (`release.yml`'s Proofs job, `sh/release-proved.sh`).
- Agents dispatch `prove`, `bench`, `ctgrind`, `fuzz` and `miri` on `quest/*` branches with `jobs`/`benchmarks`/`targets` inputs. That stays.
- `alert.yml` matches each scheduled workflow by `name:`; `sh/alert.sh check` enforces the list. `sh/release-check.sh` dispatches every workflow with an `on.schedule` on the release PR.

Trigger changes, the plan:

- Add `nightly.yml` with `schedule: "0 */6 * * *"` and `workflow_dispatch`, and call kixel-ai/quest's shared batch step first. Its rules, from `nightly-batch.md`: a run is tested when it is a `schedule` run that concluded `success` or `failure` with its test jobs run; a cancelled run (a self-cancelled skip, or a pending run the next one replaced) leaves its commit untested; only the batch job gets `actions: write`, to cancel its own run; an unreadable run history fails the step. So a skip never ends green, a red commit is not rerun until `main` moves, and a dispatch, manual or `sh/release-check.sh`'s on the release PR, always runs every suite it names on its own ref. The batch step writes the range (`base..head` and its PRs) to the job summary.
- The concurrency group is keyed on the ref (`nightly-${{ github.ref }}`) without `cancel-in-progress`, which gives GitHub's one-running, one-pending coalescing per ref, so a release PR's dispatch and `main`'s ticks never displace each other. `miri`'s 4.5-hour run fits inside a 6-hour interval, and a longer batch coalesces on its own.
- Each suite becomes a reusable workflow (`on: workflow_call`, keeping `workflow_dispatch`, losing `schedule`), and `nightly.yml` calls it. `dart-libraries`, `openssl-libraries` and `python` already take `workflow_call`. A suite's own `concurrency` with `cancel-in-progress: true` keyed on `github.ref` would let one batch cancel another's suite midway: key it so a called run never shares a group with another batch's, as `prove.yml` already guarantees for its runs on `main`.
- A called workflow's runs are listed under the caller, so every lookup of a suite's past runs by workflow file must read `nightly.yml`'s runs instead (or both, until the old runs' artifacts expire): `bench.yml`'s previous-run download (`gh run list --workflow bench.yml --event schedule`), `admin/bench-report`'s `weekly` (the same query, which writes BENCHMARKS.md's CPU tiers, and whose `--limit 20` covers only five days of 6-hour batches, so it must select the runs that uploaded `bench-*` artifacts rather than the latest 20), and `sh/fuzz-corpus.sh`'s corpus restore (`actions/workflows/fuzz.yml/runs`). `bench`'s gate (`if: github.event_name == 'schedule'`) still sees the caller's `schedule` event, and its comparison stays between consecutive bench runs on `main`, whatever the cadence.
- Drop `prove.yml`'s `push` trigger. Every batch runs `prove` as the nightly does today, checking every proof without reading the key cache, so a stale or planted entry never hides a failure. That is up to about 1,900 job-min a day at four batches, against about 4,800 a day of push runs today.
- Releases publish only nightly-green commits, through kixel-ai/quest's nightly-green check, which passes only when `nightly.yml`'s tests ran and passed on exactly the given commit and can name the newest `main` commit that did:
  - `release.yml`, on its release-plz push and on its `before` dispatch, checks the commit it publishes before its `publish` job, under the release-plz rule the maintainer picks below. A dispatch on a commit that is not green fails.
  - `dart-release.yml` checks that the tag's commit is a nightly-green `main` commit before `libraries` runs, and fails otherwise.
  - Every batch proves everything on the commit it tests, so a nightly-green commit's proofs passed: `release.yml`'s Proofs job and `sh/release-proved.sh` go. Then nothing reads `prove`'s key cache (`keys`' lookups, the `Key` steps, `admin/prove key`, the cache saves); delete what only that path used, after checking nothing else reads it.
  - Nightly-green covers what `nightly.yml` runs. `Scorecard` scores the repository, not a commit, so it gates no release; its failure still alerts.
- `Scorecard` keeps its own workflow and weekly cron. It also runs on `branch_protection_rule`, and `ossf/scorecard-action` verifies the publishing workflow's contents through its OIDC token, so calling it from another workflow risks its published score.
- `alert.yml` lists `nightly` (plus `Scorecard`, `Release`, `Dart release`, `Site deploy`), and `sh/alert.sh check` with it. It ignores the batch step's self-cancelled runs, which hit no time limit, so a red batch alerts once. [retire-alert-workflow](/quest/m3/retire-alert-workflow.md)'s Kixel Quest replacement must cover the same runs, including batches Kixel Quest dispatches later.
- `sh/release-check.sh` dispatches `nightly.yml` once on the release PR with every suite, passing its `bench` and `dart-libraries` exclusions as inputs. Update TESTING.md, CONTRIBUTING.md (its Releases section included), and the workflows' header comments that say "nightly", "daily" or "on a push to main".

Validation: once `nightly.yml` lands, its second scheduled run with `main` unchanged cancels itself, and a run after a new commit calls every suite once and writes the range. Two ticks during a running batch leave one waiting. A dispatch on a branch runs every suite while a `main` batch runs. `bench`'s gate and the fuzz corpus restore read the previous batch's artifacts. A `release.yml` dispatch on a red commit fails before publishing. `sh/release-check.sh --check` and `sh/alert.sh check` pass.

## Waiting

- kixel-ai/quest: quest/m0/ci/nightly-batch.md lands; check it is deleted on main (`gh api repos/kixel-ai/quest/contents/quest/m0/ci/nightly-batch.md` returns 404). It ships the shared batch step and nightly-green check this quest calls ([kixel-ai/quest#1150](https://github.com/kixel-ai/quest/pull/1150)).
- Maintainer: rind's weekly suites (`fuzz`, `ctgrind`, `miri`, `bench`, `timing`, `x86-cpu`, `ESP32-S3 SHA-256 layout`), about 3,800 job-min a week today, were kept weekly by the ci-speed epic on 2026-11-12 and 2026-11-18 so they fit the hosted runners. Nightly-green means "every suite `nightly.yml` ran passed on this commit", and kixel-ai/quest's plan warns that suites batched apart test different commits and almost never all pass on one. How often should they run under `nightly.yml`?
  - Every batch (Recommended) - nightly-green then covers every suite on every released commit, and kixel-ai/quest's plan already expects rind's `miri` inside the batch; about 3,800 job-min a batch, up to about 15,000 a day, a quarter of the 931 job-hours rind ran on 2026-11-18, though `fuzz`'s 183 jobs queue behind the org's 60 concurrent hosted jobs
  - Weekly, from `nightly.yml` - today's cost, but a commit is nightly-green without them, so a weekly suite's red result must gate releases separately until it passes again
  - Their own weekly crons - leaves seven cron workflows outside the entry point and outside nightly-green
- Maintainer: `release.yml` publishes from release-plz's merge commit, but a scheduled batch tests only `main`'s head at each tick, so that commit becomes nightly-green only if no other PR lands before the next tick. How does the release-plz path ship only nightly-green commits?
  - Cut from the newest nightly-green commit (Recommended) - as kixel-ai/quest's own release does: after each batch and on dispatch, `release.yml` finds the newest nightly-green `main` commit holding an unpublished release-plz version and publishes and tags there; commits landed between the release PR and that batch ship in the release, so the cut appends their PR titles to its changelog
  - Pause the merge queue after a release PR lands until a batch tests it - publishes release-plz's exact commit, but holds every merge for up to 6 hours per release
  - Publish the release-plz commit once a later nightly-green commit differs from it in no shipped file - release-gate's 2026-11-29 drift rule; exact changelogs, but publishes a commit that is not itself nightly-green, against the decision above

## Related

- [release-gate](/quest/m1/release-gate.md) - plans a release check that calls the scheduled workflows; it can call `nightly.yml` instead, and nightly-green now gates what it publishes
- [retire-alert-workflow](/quest/m3/retire-alert-workflow.md) - replaces `alert.yml`, whose list this quest edits
- [lean-runner-memory](/quest/m0/lean-runner-memory.md) - fixes the `lean` job each batch runs; its push-only `Key` step goes with the push trigger
