# [M] A failing nightly coverage gate lists the PRs that may have lost coverage

## Goal

When main's nightly `coverage` gate fails, it reports each new gap with the PRs merged since the last passing gate that may have caused it, confirmed where a coverage comparison proves it and marked *unattributed* where nothing does. The person or agent triaging the red nightly starts from that report instead of bisecting by hand. `coverage.yml` stays read-only, and pull requests and the merge queue pay nothing for it.

## Plan

Proposed on [kixel-ai/rind#1168](https://github.com/kixel-ai/rind/pull/1168), which bisected the 2026-11-26 failure by hand and found seven PRs behind it. Attributing after the merge, in the nightly, is a recommendation the maintainer has not yet confirmed (see `## Waiting`). The alternatives were advisory per-push coverage in `pr-check.yml`, and triage by hand.

- Add `admin/coverage-gate blame`. It takes the failing run's tier files, the tier files of the last run whose gate passed, and that run's commit. For each region, branch side, copy, unrun function, or stale `admin/coverage.allow` entry over the baseline, it lists candidate commits in `<last green>..<failing>`:
  - commits that touched the gap's own span (`git blame` limited to the range);
  - commits that touched tests or callers reaching that code, such as a deleted or narrowed test leaving an unchanged file uncovered, or a new caller instantiating a copy (`git log -G '<function name>'` over the range, plus test files under the crate's `tests/` and the file's own test module);
  - for a stale allowlist entry, commits in the range that changed the function or its callers.

  Candidates are leads, not verdicts. A gap is *attributed* to a PR only when the coverage records confirm it: the gap is uncovered in the failing run, covered in the last green run, and the candidate is the only one in the range touching what reaches it. Where several candidates remain, it lists all of them. Where no commit in the range explains a gap, it reports the gap as *unattributed*, never as runner drift: the evidence cannot tell a lost test apart from a runner's CPU. Each commit maps to its PR through the squash commit's `(#N)` subject.
- The gate compares per-file totals, so `blame` needs the uncovered spans themselves. It diffs the failing run's records against the last green run's records, matching regions by function and offset within the function, since lines move between the two commits.
- The last green commit is the newest run whose `gate` job passed: today a scheduled `coverage.yml` run on `main`. Once [one-nightly](/quest/m0/nightly-green/one-nightly.md) makes `coverage` a reusable suite called by `nightly.yml`, it is the newest `nightly.yml` run whose coverage suite's gate passed. The tier artifacts must still be kept then; if they have expired, `blame` says so and reports every gap as unattributed.
- `coverage.yml` stays `contents: read`. On a scheduled run whose gate fails, the `gate` job runs `blame` and uploads its report as a `coverage-blame` artifact (Markdown and JSON). A separately authorized reporter files the follow-up quest and comments on attributed PRs; see `## Waiting`. The repository forbids Actions from creating pull requests, and a write-scoped scheduled workflow would be the only non-release one.
- Test `blame` on #1168's case, using the tier artifacts of [run 46092106690](https://github.com/kixel-ai/rind/actions/runs/46092106690) and the last green run before it, or a fixture cut from them. It should attribute or list as candidates #1053, #1047, and #1102, whose changes touched the uncovered spans. It should list #1054, #1139, #1142, and #1032 as candidates, or report their gaps as unattributed: those gaps came from callers, a runner's CPU, and a stale allowlist entry, which history alone cannot pin down. It must never name a PR that is outside the range.

## Waiting

- Maintainer: should a failing nightly coverage gate attribute its gaps after the merge? Context: since 2026-11-26, nobody has owned main's red coverage gate. Coverage runs only nightly, across five tiers, for about 2 h, so no PR sees the loss it causes.
  - Attribute in the nightly (Recommended) - costs nothing on green nights and keeps PRs and the queue fast
  - Advisory per-push coverage in `pr-check.yml` - catches it before merge, but adds about 2 h of runners to every PR head
  - Triage by hand - no tooling, but each red night costs a person a bisect
- Maintainer: who files the follow-up quest and comments on the PRs named in the `coverage-blame` artifact? Context: `coverage.yml` stays read-only, and Actions in this repository cannot open pull requests.
  - The maintainer's `quest` tooling (Recommended) - `/quest-run` reads the artifact on a red nightly, files the quest through its usual PR flow, and comments with the maintainer's credentials; needs no new secret or workflow permission
  - A GitHub App with `contents` and `pull-requests` write access, in a protected environment - fully automatic, but adds a write credential to scheduled CI
  - `alert.yml` posts the report to Discord only - no write access at all, and a person files by hand

## Related

- [Landing a PR costs one short build](/quest/m0/ci-speed/merge-gate-batching.md) - its rule that a post-merge failure files a quest; this is that path for coverage
- [one-nightly](/quest/m0/nightly-green/one-nightly.md) - moves `coverage` into `nightly.yml`, which changes where the last green run is read
