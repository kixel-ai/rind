# [S] A dispatched prove bytes run reuses main's HOL Light statements

## Goal

The prove workflow's `bytes` job restores the cached HOL Light statements only on `push` (`if: github.event_name == 'push'`), so a branch dispatch that names `bytes`, as CONTRIBUTING asks before review, reprints every upstream statement program. On 2026-12-12, [run 49028681026](https://github.com/kixel-ai/rind/actions/runs/49028681026) for an armv7-only change was cancelled at the job's 60-minute limit while `axioms_aarch64.native` was still running. Locally, with no artifact cache, the x86_64 program alone took over an hour. A dispatched `bytes` run should restore main's entries, read-only and never saving from a branch, so it reprints only the programs the branch changed and finishes inside its limit.
