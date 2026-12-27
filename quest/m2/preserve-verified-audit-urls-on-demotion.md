# [S] Keep verified audit pages alive with a DEMOTED or STALE banner on replay failures

## Goal

When `admin/replay_status.py` marks Rind's `✓` entries stale (`failures == 1`) or demotes them (`failures >= 2`), `rind.kixel.me` preserves every `/verified/<slug>` audit URL and renders a prominent `STALE` or `DEMOTED` banner linking to the failing scheduled run instead of deleting the pages and breaking external deep links with 404s.

Non-goals: relaxing the `failures >= 2` demotion threshold on benchmark tables/heatmaps or marking an unverified `?` row as `✓`.

## Plan

Decided 2026-12-27 (maintainer, `/quest-plan` PR audit): ✅ keep `/verified/<slug>` URLs alive with a prominent `DEMOTED` / `STALE` banner when scheduled replays fail instead of 404ing external deep links (rejected: deleting `/verified/<slug>` pages upon demotion as `#2995` currently does).

Context: [#2567](https://github.com/kixel-ai/rind/pull/2567) and [#2995](https://github.com/kixel-ai/rind/pull/2995) demote all Rind `✓` entries after 2 consecutive scheduled replay failures (even from a runner OOM like Dec 26's `desktop` failure) and stop emitting `/verified/<slug>` audit pages, causing every external audit link to 404 until a scheduled replay passes.

Implementation steps:
1. Inspect `admin/bench-report` and `site/src/` (from `#2567`/`#2995`) where per-`✓` audit JSON/pages are generated from `benchmarks/verified.toml` and `replay_status.py`.
2. Continue generating `/verified/<slug>` pages for every `status = "full"` entry in `benchmarks/verified.toml` even when `replay_status.state` is `"stale"` or `"demoted"` (while still rendering `?` in benchmark tables and summary counts when demoted).
3. Render a prominent, unmistakable status banner at the top of `/verified/<slug>` when `state != "fresh"`, explaining whether the check is stale (`failures == 1`) or demoted to `?` (`failures >= 2`), naming the last passing commit/date and linking directly to the failing GitHub Actions run URL.
4. Add unit/snapshot tests in `admin/bench-report-test` and `site/` covering `"fresh"`, `"stale"`, and `"demoted"` replay states (confirming `/verified/<slug>` routes exist in all three states and show the banner when not `"fresh"`), and verify with `just ci` (`bench-test`, `site`).
