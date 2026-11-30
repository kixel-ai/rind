# [S] Retire alert.yml and Discord workflow alerting

## Goal

Remove `.github/workflows/alert.yml`, `sh/alert.sh`, its `sh/alert.sh check` hook in `sh/dispatch.sh`, and `DISCORD_WEBHOOK` usage on `kixel-ai/rind` once `kixel.quest` monitors all scheduled, nightly, and release workflow runs directly from GitHub runs and routes their notifications.

Non-goals: changing which scheduled or release workflows run, or modifying `kixel.quest` itself.

## Plan

Decided 2026-11-30 (maintainer, `/quest-plan` in `kixel-ai/quest`, [kixel-ai/quest#1080](https://github.com/kixel-ai/quest/pull/1080)):

- ✅ Detect failed scheduled, nightly, and release GitHub runs directly inside `kixel.quest` across every installed repository instead of maintaining per-repo `alert.yml` workflows and `DISCORD_WEBHOOK` secrets (rejected: per-repo `POST /alerts` workflow steps; waiting for `quest.toml` coalesced nightlies).

Implementation notes:

- Before deleting, verify `kixel.quest` opens an incident at `https://kixel.quest/a/<id>` (and forwards to Discord/Web Push) for failing scheduled, `Release`, `Check`, and `Dart release` runs on `kixel-ai/rind` (including timed-out jobs that GitHub reports as cancelled when a job hits `timeout-minutes`) and auto-resolves them on recovery.
- Delete `.github/workflows/alert.yml` and `sh/alert.sh`.
- Remove the `sh/alert.sh check` invocation and comment from `sh/dispatch.sh`, the `sh/alert.sh` comment in `flake.nix`, and stale `alert.yml` references in `TESTING.md` and `quest/m1/release-gate.md`.

Tests: `just check` and `just ci` pass with `alert.yml` and `sh/alert.sh` removed and no remaining references in workflows, scripts, or docs.

## Waiting

- kixel-ai/quest: [CI-run alert detection](https://github.com/kixel-ai/quest/blob/main/quest/m0/alerts/ci-runs.md) and [alert visibility and Discord forwarding](https://github.com/kixel-ai/quest/blob/main/quest/m0/alerts/visibility.md) land and are deployed on `kixel.quest` covering `kixel-ai/rind`. Check both quest files are deleted from `kixel-ai/quest`'s `main`.
