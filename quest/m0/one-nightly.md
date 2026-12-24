# [L] One batched nightly entry point runs rind's scheduled suites and refreshes main -> stable promotion

## Goal

`.github/workflows/nightly.yml` runs rind's release-gating suites on `main` once a day through `kixel-ai/quest`'s shared [`batch.yml`](https://github.com/kixel-ai/quest/blob/main/.github/workflows/batch.yml), and its [`promote.yml`](https://github.com/kixel-ai/quest/blob/main/.github/workflows/promote.yml) then keeps one zero-bump `quest-sync/main-to-stable -> stable` Promotion PR open at the newest green head, previewing each crate's next version (or closes a stale one). Every suite becomes a reusable workflow that `nightly.yml` and [release-gate](/quest/m0/release-gate.md)'s `release-checks.yml` share.

Non-goals: changing what any suite checks; merging a Promotion PR (always the maintainer, by hand); the merge queue; how agents dispatch suites on branches (`sh/select-jobs.sh`).

## Plan

Decided 2026-12-23 (maintainer, answering [kixel-ai/quest#2198](https://github.com/kixel-ai/quest/pull/2198)): ✅ raise this quest from `m4`, ahead of proof work, and rewrite [release-gate](/quest/m0/release-gate.md) in the same planning PR, amending the 2026-12-22 move in [kixel-ai/rind#2564](https://github.com/kixel-ai/rind/pull/2564) (rejected: leaving both in `m4` while the release pilot waits).

Decided 2026-12-23 (maintainer, `/quest-yolo`): ✅ the batch runs once a day, around 5am Pacific, and runs every gating suite at a new `main` head, amending the 2026-11-30 choice of a 6-hour batch scoped to each suite's changed inputs. Quest's `batch.yml` refuses `paths` with `promote: true`, since promotion needs every suite's verdict at the exact head, and a daily batch starts these suites no more often than today (rejected: every suite every 6 hours; waiting for Quest to promote on scoped suites). The [publish from `stable`](/quest/m0/release-gate.md) is daily too, ahead of the batch.

Decided 2026-11-30 to 2026-12-02 (maintainer, [kixel-ai/quest#1158](https://github.com/kixel-ai/quest/pull/1158) and [kixel-ai/rind#1384](https://github.com/kixel-ai/rind/issues/1384)), still standing:

- ✅ A coalesced batch on `main`, with weekly suites weekly and signal-only.
- ✅ A green batch refreshes one open zero-bump Promotion PR, merged only by hand, and `stable`'s queue reuses the batch's warm task-cache passes.

Quest shipped both workflows in [#2199](https://github.com/kixel-ai/quest/pull/2199) ([landed as 8e29c9e](https://github.com/kixel-ai/quest/commit/8e29c9e867f933dccd399721c74b3eb83d1626ba)), so nothing in Quest blocks this. Follow its [Nightly batches guide](https://github.com/kixel-ai/quest/blob/main/docs/github-actions.md#nightly-batches) rather than building a selector, checkpoint, trial merge or skip rule here.

- **`nightly.yml`** (`schedule` daily around 5am Pacific, off the hour, such as `17 13 * * *` UTC, plus `workflow_dispatch`; one concurrency group, never cancelling): call `batch.yml` with `promote: true`, then each pending suite, then `promote.yml` whatever the suites concluded. Pin both to one Quest commit.
- **Gating suites**, the batch's `suites` list: `build`, `Check`, `quality lints`, `regenerate`, `sanitizers`, `kani`, and `prove` in `mode: push`. They are external suites to Quest, so each ends in a job carrying Quest's checkpoint marker, written only after its tests really ran.
- **Signal-only `coverage`** runs beside a batch that has work but stays out of `suites`, since every listed suite holds promotion.
- **`weekly.yml`** calls `fuzz`, `ctgrind`, `miri`, `bench`, `timing`, `x86-cpu`, `spec-fuzz`, the ESP32 check, and `prove` in `mode: full`. It is its own workflow because `promote.yml` cancels a whole run with nothing left to do. Keep today's staggering under the organization's hosted job cap. `nanoda`, `nix-cache` and `Scorecard` keep their own workflows and crons.
- **Reusable suites**: `workflow_call` beside `workflow_dispatch`, no `schedule`, with the runner class and `ref` as inputs, and concurrency groups scoped by caller and ref so batches and `release-checks.yml` never cancel each other.
- **`prove.yml` modes**, replacing its `github.event_name` checks:
  - `push` reuses per-proof HOL Light passes (including the [replayed upstream proofs](/proofs/docs/hol-light.md#replayed-upstream-proofs)), per-module Lean verdicts and `hol-axioms`.
  - `strict`, for `release-checks.yml`, reuses only matching strict verdicts saved on `main` and verifies strictly on a miss.
  - `full` reads no cache and saves fresh strict verdicts.
  - Its `push` trigger stays until [release-gate](/quest/m0/release-gate.md) deletes it. Per the 2026-12-17 maintainer decision in [kixel-ai/rind#2198](https://github.com/kixel-ai/rind/pull/2198), a push to `main` checks Lean only when it lands a release PR.
- **Version preview**: an executable passed as `promote.yml`'s `preview`, printing each crate's next version and whether it breaks from a `release-plz` dry run in an isolated clone (its temporary checkout [shares a linked worktree's index](https://github.com/kixel-ai/quest/pull/2198)).
- **Until release-gate lands**, today's release path keeps working: `sh/release-check.sh` lists the suites it dispatches explicitly, since it discovers them from `on.schedule` today, and nobody merges a Promotion PR.
- **Run lookups** by workflow and event follow the suites to `nightly.yml` and `weekly.yml`: `bench.yml`, `admin/bench-report`, `sh/fuzz-corpus.sh`, and [replay-freshness-and-ct-badge](/quest/m1/foundations/replay-freshness-and-ct-badge.md)'s `prove` freshness.
- **Alerts** stay in `alert.yml`, one per failing suite, ignoring self-cancelled runs. Update `sh/alert.sh check`, `TESTING.md`, `CONTRIBUTING.md` and the workflow headers.

Before the first promoting schedule: `stable` must be [fast-forwarded to the latest release](https://github.com/kixel-ai/quest/pull/2198), or the first Promotion PR previews against 0.4.0, and the `promotion` environment must admit only protected `main` and hold `PROMOTION_TOKEN`.

Validation: an unchanged `main` with the Promotion PR in sync cancels itself; with the PR missing or stale it repairs or closes it without rerunning a suite; a red gating suite blocks promotion while a red `coverage` or weekly suite only alerts; overlapping ticks coalesce; `sh/release-check.sh --check` and `sh/alert.sh check` pass; `bench` and fuzzing find their previous artifacts. Done once a green batch on `main` opens a Promotion PR pinned to its head.

## Related

- [release-gate](/quest/m0/release-gate.md) - `release-checks.yml`, `stable`'s queue, and the scheduled publish from `stable`
