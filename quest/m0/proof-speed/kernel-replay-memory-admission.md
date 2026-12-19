# [S] Validate bounded kernel_replay memory and concurrency on Linux cgroup v2

## Goal

Measure and confirm on a capped Linux cgroup v2 host (`azure-x64`) that the bounded Lean admission landed in [kixel-ai/rind#2224](https://github.com/kixel-ai/rind/pull/2224) (per-user `lean.lock` cross-checkout serialization, `admin/memory-budget --live` headroom re-sampling, `RIND_PROVE_MAX_MEMORY_GIB=32`, worker cap of 4, `sh/subshell.sh`'s 32G/40G/8G systemd scope, and `admin/kernel-replay.lean`'s bounded `Std.Mutex` worker pool with reachable-only `buildChunkEnv`) completes full strict verification — both solo and with two competing checkouts — without page-cache refault thrashing or IO PSI bleed, refreshing `admin/prove`'s measured-figure comments if measurements warrant tighter parameters and closing [#1985](https://github.com/kixel-ai/rind/issues/1985).

Non-goals: weakening declaration replay or `proofs/KernelReplayFixture.lean` rejection, re-introducing cgroup-keyed multi-locking (superseded by the single per-user `lean.lock` decision in [kixel-ai/rind#2224](https://github.com/kixel-ai/rind/pull/2224)), reducing individual Lean proof modules' kernel memory ([heavy-kernel-checks](/quest/m0/proof-speed/heavy-kernel-checks.md)), or moving replay admission upstream into `kixel-ai/quest`.

## Plan

Culprit PR: [kixel-ai/rind#1772](https://github.com/kixel-ai/rind/pull/1772) introduced static `admin/memory-budget` and uncapped `jobs_fitting 6 8`, which selected `-j 17` on a 126 GiB `background.slice` and caused 92–113.7 GiB single-run RSS and 210M page-cache refaults under two concurrent runs ([#1985](https://github.com/kixel-ai/rind/issues/1985)).

Updated 2026-12-18 (maintainer, `/quest-plan` after [kixel-ai/rind#2224](https://github.com/kixel-ai/rind/pull/2224)): ✅ narrow this quest to live Linux cgroup v2 validation, worker-curve re-measurement, and closing [#1985](https://github.com/kixel-ai/rind/issues/1985) rather than re-implementing live headroom, locking, or streaming replay (already landed in [kixel-ai/rind#2224](https://github.com/kixel-ai/rind/pull/2224), which also replaced multi-ancestor cgroup lock paths with a single per-user `${XDG_CACHE_HOME:-$HOME/.cache}/rind/locks/lean.lock`).

Implementation steps:

1. **Measure the post-#2224 streamed `admin/kernel-replay.lean` on `azure-x64`:**
   - Run `admin/kernel-replay.lean` across `-j` / `--workers` = `1, 2, 3, 4` on the current proof tree inside `sh/subshell.sh`'s capped Linux cgroup v2 scope (`MemoryHigh=32G`, `MemoryMax=40G`, `MemorySwapMax=8G`), recording peak RSS, cgroup `memory.peak`, swap peak, `workingset_refault_file`, memory/IO PSI deltas, and wall time.
   - Check whether `jobs_fitting 6 8 4` / `jobs_fitting 4 11 4` parameters and the measured-figure comments in `admin/prove` should be updated to match the new streamed replay footprint (whichever of this quest and [heavy-kernel-checks](/quest/m0/proof-speed/heavy-kernel-checks.md) lands second refreshes the shared `jobs_fitting` figures and comments).
2. **Validate concurrent checkouts end-to-end:**
   - Start two competing checkouts running `sh/subshell.sh prove -- admin/prove lean` simultaneously in `background.slice` on `azure-x64`.
   - Confirm `hold_lean_host` (`lean.lock`) serializes the second run cleanly, verify `memory.peak`, swap peak, `workingset_refault_file`, and sibling CI IO PSI stay low, and verify both complete strict verification cleanly.
   - Add a deterministic unit test in `admin/memory-budget-test` exercising `hold_lean_host` lock contention (second process blocks until the first releases `lean.lock`) if not already covered.
3. **Close [#1985](https://github.com/kixel-ai/rind/issues/1985)** with the before/after measurements recorded in the PR description.

## Hosts

- linux - requires Linux cgroup v2 measurement and concurrent `kernel_replay` validation on `azure-x64`

## Closes

- [#1985](https://github.com/kixel-ai/rind/issues/1985)

## Related

- [Cut the kernel memory of the heaviest Lean proof modules](/quest/m0/proof-speed/heavy-kernel-checks.md) - lowers the single-worker kernel memory floor in the heaviest proof modules
- [Proof checks run fast on pushes and dev, with strict full verification on release gates](/quest/m0/proof-speed/README.md) - overarching proof speedup epic
