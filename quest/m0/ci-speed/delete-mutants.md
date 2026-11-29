# [S] Mutation testing is gone

## Goal

rind runs no mutation testing: `mutants.yml`, `admin/mutants`, `.cargo/mutants.toml`, and every reference to them (`sh/release-check.sh`, `sh/dispatch.sh`, `flake.nix`, UPSTREAM.md's cargo-mutants entries, CONTRIBUTING.md, TESTING.md, and comments in code that cite a mutant) are deleted, so its jobs no longer take the org's shared hosted-runner slots.

## Plan

Decided 2026-11-29 (maintainer, /quest-plan after the rind 0.4.0 release): ✅ delete it all (rejected: keep `admin/mutants` and mutants.yml's dispatch for targeted runs, deleting only the weekly schedule and release-check's campaign; cap the weekly run to one architecture and a job-hour budget). The evidence put to the maintainer:

- The weekly campaign had not finished in weeks. The 2026-11-21 run used 251 runner-hours over 61 jobs before it was cancelled, and the four scheduled runs before it were cancelled or failed.
- 0.4.0's release check queued 200 shards of about 3 hours each behind the workflow's `max-parallel` cap of 10, which put it at 2 to 3 days. The release shipped without it, and its run was cancelled.
- What it found this month came from targeted runs: 9 surviving mutants on `main` ([kixel-ai/rind#784](https://github.com/kixel-ai/rind/pull/784)), and an adapter campaign ([kixel-ai/rind#792](https://github.com/kixel-ai/rind/pull/792)) showing a reversed ticket-length check passed its tests. Keeping the campaign running took at least five maintenance PRs: #699, #717, #725, #804, #1068.
- Hosted minutes are free for a public repository, but its jobs hold the org's 60 shared concurrent slots, which delays every other workflow.

Tests added to kill mutants stay: they test behavior. Delete only comments whose sole point is a mutant, and reword those that also explain the test.
Leave old CHANGELOG entries as they are: they are history.

## Related

- [Releases gate on CI alone](/quest/m1/release-gate.md) - waits on this, so the release check it automates runs no mutants
