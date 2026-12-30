# m4: adoption, CI/release waits, and deferred work

## Goal

Adoption beyond MoQ, consumer docs and migration examples ([consumer-docs](/quest/m4/consumer-docs/README.md)), announcements and crates.io housekeeping, CI/release follow-ups to [release-gate](/quest/m0/release-gate.md), pre-1.0 public API cleanup ([api-cleanup](/quest/m4/api-cleanup/README.md)), Phase 2 C-ABI displacement ([c-abi](/quest/m4/c-abi/README.md)), and work deferred by priority or waiting on an outside party or an upstream release.

## Plan

Quests blocked on the outside world record their condition directly under
`## Waiting` (see [kixel-ai/quest](https://github.com/kixel-ai/quest)), with a
concrete command or URL to check whether the condition holds. Ranked behind
hot-tier formal verification (`m1` through `m2`) and ahead of performance and parked
work (`m5`). ([readme-positioning-and-checked-claims](/quest/m0/readme-positioning-and-checked-claims.md) and [test-diet](/quest/m0/test-diet/README.md) were promoted to `m0` on 2026-12-27.)
