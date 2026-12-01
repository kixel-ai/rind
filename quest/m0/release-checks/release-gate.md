# [M] Every release path runs release-checks.yml on the commit it ships

## Goal

rind's release checks are one reusable workflow, `.github/workflows/release-checks.yml`, and nothing publishes until it passes on the exact commit that ships:

- A release-plz pull request (`release-plz-*` into `main`) is a release pick, as `RISK.md`'s new `## Releases` section says. When the merge queue picks it, the queue builds it alone, runs `release-checks.yml` on that candidate beside its gate, and lands it only once both pass. The commit that lands is the commit `release.yml` publishes.
- A direct cut runs `release-checks.yml` on the commit it publishes before publishing anything, and every publish job builds and attests that same commit. Direct cuts are `release.yml`'s `before` dispatch, its PyPI release of `pyrind-cryptography` from a commit that was not a release pick, and `dart-release.yml`'s two tag paths.

Once the maintainer approves a release PR, it lands and publishes within a few hours with no agent or person waiting on it. `sh/release-check.sh`, `just release-check`, `sh/release-proved.sh` and `release.yml`'s Proofs job go.

Non-goal: making the release checks fast, which [speed](/quest/m0/release-checks/speed.md) owns.

## Plan

Why: rind 0.4.0's release (release PR [kixel-ai/rind#1058](https://github.com/kixel-ai/rind/pull/1058), 2026-11-27 to 29) needed the maintainer and an agent for about two days:

- `just release-check` is a local script that dispatches every scheduled workflow on the release PR and waits for all of them. An agent's two-hour background limit killed it twice before it recorded a status.
- Every merge to `main` rewrites the release PR, so a passed check went stale mid-run: [kixel-ai/rind#1178](https://github.com/kixel-ai/rind/pull/1178), a bench-harness bump, moved the head while ctgrind was still running.
- Mutation testing of everything since 0.3.2 needed 2 to 3 days. It is deleted, so the check runs none.

Decided 2026-11-29 (maintainer, /quest-plan), still standing:

- ✅ Releases gate on CI alone (rejected: keeping the release waiting on mutation testing, made faster some other way; dropping the quest and running the check by hand).
- ✅ The maintainer approves the release PR whenever they want a release, and it lands by itself once its release checks pass (rejected: merging whenever the check passes, which ships every green `main` and takes release timing from the maintainer; the check only reporting and the maintainer merging by hand). CONTRIBUTING.md's Reviews section changes to match.
- A release PR that raises rind's minor version doesn't land on approval alone while the benchmark refresh CONTRIBUTING.md's Releases section requires is missing: approval plus passing checks must not skip it. How the gate tells (the refresh quest still in the tree, or BENCHMARKS.md unchanged since the last minor release) is the implementer's call.
- ✅ A pass means every job the release checks run passed, with no list of tolerated failures. The maintainer held 0.4.0 for a clean run rather than accept failures in unpublished crates.

Decided 2026-12-01 (maintainer, the cross-repo release model in [kixel-ai/quest#1154](https://github.com/kixel-ai/quest/pull/1154), `quest/m0/ci/release-candidate-checks.md`), superseding this quest's 2026-11-29 drift rule and its recommendation to call the scheduled workflows on the release branch's pushes:

- ✅ Every release candidate runs the release checks on itself before it ships or lands: "run the nightly after hitting the merge button". No verdict carries from one commit to another (rejected: a pass carrying to a newer head whose diff ships nothing new, the 2026-11-29 drift rule; releasing only a commit a scheduled batch found green).
- ✅ A `release-plz-*` pull request is a release pick in the `main` queue and runs `release-checks.yml` on its candidate ("run nightly after hitting the merge button on release plz"). There is no separate post-merge nightly gate.
- ✅ A direct cut calls `release-checks.yml` on the commit it publishes, before publishing.
- ✅ The release checks are rind's nightly suites minus interop and weekly-only suites. Weekly suites are signal only, and interop never gates a release.

The plan:

- `release-checks.yml` (`on: workflow_call` with a `ref` input, plus `workflow_dispatch`) takes the exact commit to test and forwards it to every suite it calls. Each suite checks out that commit, not the event's SHA, and computes its cache keys from it, so a `before` dispatch at one commit that publishes another tests the one it publishes. It calls the suites [one-nightly](/quest/m0/nightly-green/one-nightly.md) makes reusable, with the scope [speed](/quest/m0/release-checks/speed.md) sets: `build` (less its signal-only legs), `Check`, `quality lints`, `regenerate`, `sanitizers`, `python`, `openssl-libraries`, and `prove` through Quest's task cache, so unchanged proofs are cache hits. Interop leaves it: `build`'s `openmls` job runs openmls's own suite and vectors against rind-openmls, whose failures are often openmls's. `dart-libraries` stays out for today's reason: it builds against crates the release has yet to publish, and `dart-release.yml` runs it after. `bench`, `ctgrind`, `fuzz`, `miri`, `timing`, `x86-cpu`, the ESP32 check, `coverage`'s measurement, and `prove`'s long uncached checks (`spec-tests`, `vg`, `neon`) are signal.
- Add `RISK.md` with a `## Releases` section listing the source pattern `release-plz-*`, in the grammar kixel-ai/quest's `isRelease` reads. Record the release candidate's build timeout beside it, longer than the gate's, from the release checks' measured time.
- Our runner groups (`public`, `public-windows`, `public-aarch32`) admit workflows by path at `refs/heads/main`, and a release pick runs on a `quest-queue/main/` ref. So `queue.yml` calls `kixel-ai/rind/.github/workflows/release-checks.yml@main`, as it calls `queue-build.yml@main` today, and `release-checks.yml` calls each suite at `@main` too, never with a local `./` path. Each self-hosted job runs only for a queue candidate's push or a dispatch on `main`, as kixel-ai/dotfiles' `windows.md` bounds its group. main's copy then runs against every candidate's tree, so the suites follow `queue-build.yml`'s header rule on local actions, or the PR records why a local action is safe there. Each class's group must admit those workflow paths; list them in this quest's PR for dotfiles.
- `queue.yml` runs `release-checks.yml` on pushes to the release-candidate ref the queue builds (under `quest-queue/main/`, as `release-candidate-checks.md` defines it), beside `queue-build.yml`, and `kixel.quest release` reads that run on the candidate commit.
- Every publish path builds the commit the release checks passed on, not whatever its checkout's `HEAD` is:
  - `release.yml` passes that commit to every job. `sh/pypi-unpublished.sh`, `sh/openssl-unreleased.sh`, `sh/released-crates.sh`, the wheel and library builds, and the attestations take it explicitly. Where a job uses a tag release-plz created, it checks that the tag names that commit and fails otherwise.
  - `release.yml`'s release-plz path checks that the commit it publishes is one whose release-checks run passed as a release candidate, from the Actions API, and otherwise runs `release-checks.yml` on it as a direct cut first.
  - A direct cut never calls `release-checks.yml` with its own push event, which the self-hosted jobs don't admit. Its workflow dispatches `release-checks.yml` on `main` with the commit to test as its `ref` input (with an App token that can dispatch), waits for that run, and publishes only when every leg the release checks expect reports either a fresh pass or a verified Quest task-cache hit for its full task key ([speed](/quest/m0/release-checks/speed.md)); a leg with neither is a failure. This holds for `pyrind-cryptography`'s cut from an ordinary push and for both `dart-release.yml` tag paths.
  - `pyrind-cryptography`'s PyPI release, which release-plz doesn't know, is a direct cut whenever its commit was not a release pick, so a version bump that lands as an ordinary PR still ships only after `release-checks.yml` passes on that commit. Select each unpublished PyPI version independently of release-plz's versions, as `sh/pypi-unpublished.sh` does today.
  - `dart-release.yml`'s `rind-dart-v*` path (`libraries` then `publish`) and its `rind-cryptography-v*` path (the `cryptography` job, which skips `libraries`) both start with one job that fails unless the tag's commit is on `main`, then dispatches `release-checks.yml` on `main` for it and waits, as direct cuts do. Both publish jobs need that job.
  - A tag on a commit from before this change runs that commit's own `dart-release.yml`, without the gate, and the same holds for `release.yml` at an old commit. So enforce the gate where an old workflow can't skip it: the `publish` and `pub.dev` environments, which hold crates.io's and pub.dev's trusted publishing, require a deployment protection rule that passes only when `release-checks.yml` passed on the deploying commit (through the Kixel Quest App's release check, or a GitHub App rule this repository runs). Verify with a tag on a commit that has the old workflow.
  - The record of what passed is a `release-checks` commit status that `release-checks.yml` sets on the exact commit it tested (its `ref` input), not the run's own head SHA, which a dispatch on `main` shares with `main`'s head. Publishers and the environments' rule read that status, never a run looked up by its SHA.
  - The environments' rule approves the commits a job will publish, not the event's SHA: it establishes them from the run itself (for a push, the run's check suite's `before..after`, walking release-plz commits as `sh/release.sh` does; for a dispatch, the `before` input, which `release.yml`'s `run-name` carries) and passes only when each has a successful `release-checks` status. It rejects a run whose commits it can't establish, such as one from an old workflow without the `run-name`. Each protected job also checks, in its first step, the status of the exact commit it is about to publish. The test where the selected SHA differs from the event SHA exercises both, including one where the older selected commit passed and the event's head failed.
  - Opening and updating the release-plz PR (`sh/release.sh`'s `release-plz release-pr`) moves out of the protected `release` job into its own job outside the `publish` environment, with a credential scoped to pull requests, so the rule never blocks the PR that becomes the next release pick.
- Delete `sh/release-check.sh` and `just release-check`, `sh/release-proved.sh`, `release.yml`'s Proofs job, and `prove.yml`'s `push` trigger together, since the release checks run `prove` on the commit itself. Remove `sh/dispatch.sh`'s `run sh/release-check.sh --check` in the workflow-check module and the script from that module's path filter in the same change. Update CONTRIBUTING.md's release sections (the `just release-check` lines) and TESTING.md.
- A failed release check drops the pick, as any failed candidate does, and leaves the approval standing, so a fix on `main` plus release-plz's next update to the PR runs it again. Kixel Quest alerts on it.

Tests: on the real surface, a release-plz PR picked into the queue gets its self-hosted legs on our runner classes and `release-checks.yml` on its candidate and lands only after it passes. A `release.yml` dispatch on a commit whose release checks fail publishes nothing. A `rind-cryptography-v*` tag on a commit not on `main` publishes nothing. `sh/pypi-unpublished.sh` given a commit reads that commit's manifests, not `HEAD`'s. A `before` dispatch whose selected commit differs from the event's SHA tests and publishes the selected one. A tag on a commit with the old `dart-release.yml` publishes nothing.

## Waiting

- kixel-ai/quest: quest/m0/ci/release-candidate-checks.md lands; check it is deleted on main (`gh api repos/kixel-ai/quest/contents/quest/m0/ci/release-candidate-checks.md` returns 404). It ships `RISK.md`'s release patterns, the queue building a release pick alone on a release-candidate ref, and `kixel.quest release` reading the candidate's run ([kixel-ai/quest#1154](https://github.com/kixel-ai/quest/pull/1154)).

## Required

- [one-nightly](/quest/m0/nightly-green/one-nightly.md) - makes the suites reusable workflows `release-checks.yml` calls

## Related

- [speed](/quest/m0/release-checks/speed.md) - what the release checks run, and where
- [retire-alert-workflow](/quest/m3/retire-alert-workflow.md) - the alerting a failed release check goes through once `alert.yml` is gone
