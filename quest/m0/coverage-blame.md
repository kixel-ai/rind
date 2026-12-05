# [M] A failing nightly coverage gate lists the PRs that may have lost coverage

## Goal

When main's nightly `coverage` gate fails, it reports each new gap with the PRs merged since the last passing gate that may have caused it, confirmed where a same-host coverage comparison at the PR and its parent proves it and marked *unattributed* where nothing does. The person or agent triaging the red nightly starts from that report instead of bisecting by hand. `coverage.yml` stays read-only, and pull requests and the merge queue pay nothing for it.

## Plan

Proposed on [kixel-ai/rind#1168](https://github.com/kixel-ai/rind/pull/1168), which bisected the 2026-11-26 failure by hand and found seven PRs behind it.

Decided 2026-12-05 (maintainer, /quest-run): the nightly attributes each new coverage gap to candidate PRs from history, and a gap with no confirmed cause is reported as *unattributed*, never as drift. Quest tooling with write access files the follow-up and comments on the PRs, while `coverage.yml` stays read-only and uploads its report as an artifact. Rejected: a report only, with nobody filing or commenting; no attribution, leaving triage by hand.

- Add `admin/coverage-gate blame`. It takes the failing run's tier files, the tier files of the last run whose gate passed, and that run's commit. For each region, branch side, copy, unrun function, or stale `admin/coverage.allow` entry over the baseline, it lists candidate commits in `<last green>..<failing>`:
  - commits that touched the gap's own span (`git blame` limited to the range);
  - commits that touched tests or callers reaching that code, such as a deleted or narrowed test leaving an unchanged file uncovered, or a new caller instantiating a copy (`git log -G '<function name>'` over the range, plus test files under the crate's `tests/` and the file's own test module);
  - for a stale allowlist entry, commits in the range that changed the function or its callers.

  Candidates are leads, not verdicts, even when only one remains: a path only some CPUs reach can change between runners while an unrelated PR is the sole candidate. `blame` lists every candidate for each gap that is uncovered in the failing run and covered in the last green run, and reports a gap with no candidate as *unattributed*, never as runner drift. A gap is *attributed* to a PR only after the triager confirms it on one host, measuring the affected crate's coverage at the candidate and at its parent; until then it stays unattributed with its candidates listed. Each commit maps to its PR through the squash commit's `(#N)` subject.
- The gate compares per-file totals, so `blame` needs the uncovered spans themselves. It diffs the failing run's records against the last green run's records, matching regions by function and offset within the function, since lines move between the two commits.
- The last green commit is the newest run whose `gate` job passed: today a scheduled `coverage.yml` run on `main`. Once [one-nightly](/quest/m0/nightly-green/one-nightly.md) makes `coverage` a reusable suite called by `nightly.yml`, it is the newest `nightly.yml` run whose coverage suite's gate passed. The tier artifacts must still be kept then; if they have expired, `blame` says so and reports every gap as unattributed.
- `coverage.yml` stays `contents: read`. On a scheduled run whose gate fails, the `gate` job runs `blame` and uploads its report as a `coverage-blame` artifact (Markdown and JSON). The maintainer's `quest` tooling reads that artifact on a red nightly, files the follow-up quest through its usual PR flow, and comments only on PRs it confirmed as above, with its own credentials, so no new secret or workflow permission is needed. The repository forbids Actions from creating pull requests, and a write-scoped scheduled workflow would be the only non-release one.
- Test `blame` on #1168's case, using the tier artifacts of [run 46092106690](https://github.com/kixel-ai/rind/actions/runs/46092106690) and the last green run before it, or a fixture cut from them. It should list as candidates #1053, #1047, and #1102, whose changes touched the uncovered spans. It should list #1054, #1139, #1142, and #1032 as candidates, or report their gaps as unattributed: those gaps came from callers, a runner's CPU, and a stale allowlist entry, which history alone cannot pin down. It must never name a PR that is outside the range.

## Related

- [The thinner merge gate's compute per merged PR is measured](/quest/m0/ci-speed/merge-gate-batching.md) - moved checks off the merge gate to runs after the merge, where a failure only alerts through `alert.yml`; this gives coverage's failures an owner
- [one-nightly](/quest/m0/nightly-green/one-nightly.md) - moves `coverage` into `nightly.yml`, which changes where the last green run is read
