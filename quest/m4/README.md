# m4: adoption, CI/release waits, and deferred work

## Goal

Adoption beyond MoQ, consumer docs and migration examples ([consumer-docs](/quest/m4/consumer-docs/README.md)), announcements and crates.io housekeeping, CI/release follow-ups to [release-gate](/quest/m0/release-gate.md), test-suite cleanup ([test-diet](/quest/m4/test-diet/README.md)), pre-1.0 public API cleanup ([api-cleanup](/quest/m4/api-cleanup/README.md)), and work deferred by priority or waiting on an outside party or an upstream release.

## Plan

Quests blocked on the outside world record their condition directly under
`## Waiting` (see [kixel-ai/quest](https://github.com/kixel-ai/quest)), with a
concrete command or URL to check whether the condition holds. Ranked behind
formal verification (`m1` through `m3`) and ahead of performance and parked
work (`m5`).
