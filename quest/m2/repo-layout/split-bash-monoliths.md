# [M] Split dispatch.sh and prove Bash monoliths into modular scripts

## Goal

Decompose the two largest Bash monoliths — `tools/ci/dispatch.sh` (1,213 lines) and `tools/prove/prove` (4,804 lines) — into focused, `shellcheck`-clean Bash modules behind thin top-level entrypoints, preserving exact CLI flags, exit codes, proof cache keys, and native Windows Git-Bash compatibility.

Non-goals: porting `dispatch.sh` or `prove` to Python, changing which checks or proofs run, or invalidating existing proof cache keys.

## Plan

Settled 2026-12-11 (maintainer, `/quest-plan`): ✅ modularize `dispatch.sh` and `prove` in Bash under full `shellcheck` (rejected: rewriting them in Python, or leaving the 1.2kL and 4.8kL monoliths intact).

Implementation guidance:

1. **Split `tools/ci/dispatch.sh`:**
   - Keep `tools/ci/dispatch.sh` as the thin CLI/orchestrator entrypoint.
   - Extract `tools/ci/dispatch/modules.sh` (declarative module registry and scope matchers), `tools/ci/dispatch/scheduler.sh` (heavy/light parallel lane runner and `CHECK_FAIL_FAST` handling), and per-domain runner files under `tools/ci/dispatch/runners/` (`rust.sh`, `bindings.sh`, `docs.sh`, `proofs.sh`, `meta.sh`).
2. **Split `tools/prove/prove`:**
   - Keep `tools/prove/prove` as the thin subcommand dispatcher.
   - Extract `tools/prove/lib/common.sh` (env/platform/memory-budget/locking/cache-key helpers) and per-subcommand scripts under `tools/prove/cmd/` (`bytes.sh`, `hol-light.sh`, `cosim.sh`, `vg.sh`, `dalek.sh`, `lean.sh`, `quotes.sh`, `spec-tests.sh`, `session.sh`).
   - Preserve `tools/prove/windows-shell` compatibility (no Linux-only Bashisms in shared helpers).
3. **Validation:**
   - Record `tools/prove/prove key` outputs before and after to confirm identical cache keys.
   - Run `shellcheck` on every new/edited `.sh` file, `tools/ci/test-dispatch.sh`, `tools/prove/prove quotes`, a scoped `tools/prove/prove lean` check, and `just ci`.

## Required

- [Unify sh/ and admin/ into tools/ with shared Python package and full shellcheck](/quest/m2/repo-layout/unify-tools-tree.md) - establishes `tools/ci/`, `tools/prove/`, and full `shellcheck` coverage first
