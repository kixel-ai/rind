# m4: adoption, 1.0 & audit, C-ABI, verified compilation, and deferred waits

## Goal

Adoption beyond MoQ, consumer docs and migration examples ([consumer-docs](/quest/m4/consumer-docs/README.md)), announcements and crates.io housekeeping, CI/release follow-ups to [release-gate](/quest/m0/release-gate.md), tooling consolidation ([prune-admin-tooling](/quest/m4/prune-admin-tooling.md)), pre-1.0 public API cleanup ([api-cleanup](/quest/m4/api-cleanup/README.md)), the Phase 1 outside security audit and `1.0.0` release path ([audit-prep-and-0-7-0](/quest/m4/audit-prep-and-0-7-0.md), [one-dot-zero-and-audit](/quest/m4/one-dot-zero-and-audit.md)), Phase 2 C-ABI displacement ([c-abi](/quest/m4/c-abi/README.md)), pulling `rustc`/LLVM out of the TCB ([expand-binary-level-verification](/quest/m4/expand-binary-level-verification.md), [verified-rust-compilation-pilot](/quest/m4/verified-rust-compilation-pilot.md)), and work deferred by priority or waiting on an outside party or an upstream release ([lake-on-demand-cache](/quest/m4/lake-on-demand-cache.md)).

## Plan

Quests blocked on the outside world record their condition directly under
`## Waiting` (see [kixel-ai/quest](https://github.com/kixel-ai/quest)), with a
concrete command or URL to check whether the condition holds. Ranked behind
hot-tier formal verification (`m1` through `m2`) and ahead of performance and parked
work (`m5`). ([readme-positioning-and-checked-claims](/quest/m0/readme-positioning-and-checked-claims.md) and `test-diet` were promoted to `m0` on 2026-12-27.)
