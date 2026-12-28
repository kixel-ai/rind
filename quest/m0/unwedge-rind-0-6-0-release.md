# [S] Verify scheduled replay and stable promotion for rind 0.6.0

## Goal

Confirm a clean scheduled nightly and weekly prove run, a current replay on
rind.kixel.me and a Promotion PR for stable before shipping rind 0.6.0.

## Plan

After [#3113](https://github.com/kixel-ai/rind/pull/3113), confirm the daily
release PR proposes rind 0.6.0 and all eight adapters. Keep every breaking
change since 0.5.0 in that release.

On December 28, 2026, [nightly](https://github.com/kixel-ai/rind/actions/runs/52152563494)
failed Check and powerset and skipped promotion. [Weekly prove](https://github.com/kixel-ai/rind/actions/runs/52176857267)
failed both VG jobs. Lean passed in both runs. Check the next schedules,
then run `python3 admin/replay_status.py` and verify promotion. Leave
publishing to the release workflow.

## Waiting

- GitHub Actions: scheduled nightly and weekly prove must pass and replay must leave `stale`. Check the scheduled runs and `python3 admin/replay_status.py`.

## Related

- [Gate stable with release-checks.yml and publish from it daily](/quest/m0/release-gate.md) - moves publishing onto stable
- [Refresh the benchmark report before rind 0.6.0](/quest/m5/bench-report-refresh.md) - required before shipping
