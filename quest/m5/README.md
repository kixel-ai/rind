# m5: performance, benchmarks, and parked work

## Goal

Lowest-priority work: hot-tier speedups ([speed](/quest/m5/speed/README.md)) and
weekly Azure benchmark runner routing ([azure-bench-workflow](/quest/m5/azure-bench-workflow.md)).
The [pre-0.6.0 benchmark refresh](/quest/m0/bench-report-refresh.md) is promoted
to `m0` as a `0.6.0` release blocker and rolls back here for `0.7.0` in the PR
that lands the `0.6.0` refresh.

## Plan

Performance work is deprioritized behind hot-tier formal verification (`m1` through
`m2`) and adoption/external waits (`m4`). Fork offers remain tracked in
[UPSTREAM.md](/UPSTREAM.md) at the maintainer's call. Their November 2026
drafts are in git history, as `admin/upstream-report-drafts.md`. (`armv7-bench-pi` was retired on 2026-12-27 alongside the `armv7` assembly backend cut in [kixel-ai/rind#3126](https://github.com/kixel-ai/rind/pull/3126).)
