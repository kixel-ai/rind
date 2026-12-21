# [M] Validate bounded kernel_replay memory and separate Lean lock-wait admission

## Goal

Separate `flock` lock-wait admission (`hold_lean_host` in `admin/prove`) from execution timeout accounting so a contending scoped Lean run (`admin/prove lean <Module>`) queued behind a full kernel replay receives its execution budget after lock acquisition instead of timing out at 55 minutes (exit 124), while retaining the per-user memory protection and checkout locks landed in [kixel-ai/rind#2224](https://github.com/kixel-ai/rind/pull/2224) (per-user `lean.lock` cross-checkout serialization, `admin/memory-budget --live` headroom re-sampling, `RIND_PROVE_MAX_MEMORY_GIB=32`, worker cap of 4, `sh/subshell.sh`'s 32G/40G/8G systemd scope, and `admin/kernel-replay.lean`'s bounded `Std.Mutex` worker pool with reachable-only `buildChunkEnv`). Measure and confirm on a capped Linux cgroup v2 host (`azure-x64`) that full strict verification — both solo and with two competing checkouts — completes without page-cache refault thrashing or IO PSI bleed, refreshing `admin/prove`'s measured-figure comments if measurements warrant tighter parameters and closing [#1985](https://github.com/kixel-ai/rind/issues/1985) and [#2270](https://github.com/kixel-ai/rind/issues/2270).

Non-goals: weakening declaration replay or `proofs/KernelReplayFixture.lean` rejection, re-introducing cgroup-keyed multi-locking (superseded by the single per-user `lean.lock` decision in [kixel-ai/rind#2224](https://github.com/kixel-ai/rind/pull/2224)), reducing individual Lean proof modules' kernel memory ([heavy-kernel-checks](/quest/m0/proof-speed/heavy-kernel-checks.md)), replacing `lean.lock` with a multi-slot memory-weighted semaphore before live measurements establish safe concurrent headroom (file a separate issue if post-fix waits still bottleneck), or moving Lean-specific replay locking upstream into `kixel-ai/quest`.

## Plan

Culprit PR: [kixel-ai/rind#1772](https://github.com/kixel-ai/rind/pull/1772) introduced static `admin/memory-budget` and uncapped `jobs_fitting 6 8`, which selected `-j 17` on a 126 GiB `background.slice` and caused 92–113.7 GiB single-run RSS and 210M page-cache refaults under two concurrent runs ([#1985](https://github.com/kixel-ai/rind/issues/1985)).

Updated 2026-12-18 (maintainer, `/quest-plan` after [kixel-ai/rind#2224](https://github.com/kixel-ai/rind/pull/2224)): ✅ narrow this quest to live Linux cgroup v2 validation, worker-curve re-measurement, and closing [#1985](https://github.com/kixel-ai/rind/issues/1985) rather than re-implementing live headroom, locking, or streaming replay (already landed in [kixel-ai/rind#2224](https://github.com/kixel-ai/rind/pull/2224), which also replaced multi-ancestor cgroup lock paths with a single per-user `${XDG_CACHE_HOME:-$HOME/.cache}/rind/locks/lean.lock`).

Updated 2026-12-21 (maintainer, `/quest-import` for [#2270](https://github.com/kixel-ai/rind/issues/2270)): ✅ fold [#2270](https://github.com/kixel-ai/rind/issues/2270) into this quest (bumping size `[S]` -> `[M]`) to separate `flock` lock-wait admission (`admin/prove:765-784,1773-1777,3121-3128,7067,7082,7219-7309`) from execution timeout accounting while retaining `#2224`'s per-user memory protection and checkout locks (rejected: tracking `#2270` as a separate quest colliding on the same `lean.lock` and `azure-x64` validation surface; dropping `lean.lock` serialization; moving Lean-specific locking into `kixel-ai/quest`).

Existing in-flight work: draft PR [kixel-ai/rind#2374](https://github.com/kixel-ai/rind/pull/2374) already added a real-process `hold_lean_host` contention test to `admin/memory-budget-test` and hit the same `lean.lock` wait blockage on `azure-x64`; reconcile with or build on it when implementing.

Implementation steps:

1. **Separate `flock` lock-wait admission from execution timeout accounting (`admin/prove`, `TESTING.md`):**
   - Cover every `hold_lean_host` / `release_lean_host` path (`admin/prove:765-784`, `1773-1777` for aarch64 `arm_pilot`, `3121-3128` for `lean ArmPilot`, `7067` for `external-kernels`, `7082` for scoped `admin/prove lean <Module>`, and `7219-7309` for full `admin/prove lean`) while preserving per-checkout locks (`hold lean`, `hold lake`, `hold scratch`) and `#2224`'s memory caps.
   - Acquire `lean.lock` in an admission phase *outside* `quest gate`'s execution deadline (e.g., a pre-gate admission wrapper or flag that waits on `lean.lock` with a bounded admission deadline, records admission start/acquired/wait separately from execution start/end, passes the held descriptor/token so `hold_lean_host` inside `admin/prove` reuses it without re-blocking, and launches `quest gate sh/subshell.sh prove -- admin/prove ...` only after acquisition). Keep direct `admin/prove` invocation safe via `hold_lean_host`, bound the wait so contention cannot hang silently forever, and ensure cancellation (SIGINT/SIGTERM) cleanly releases the waiter without leaving orphaned processes or stale lock holders.
   - Document the gated invocation in `TESTING.md` so scoped and full Lean runs use the separated admission path.
   - Extend `admin/memory-budget-test` with deterministic regression tests that hold `lean.lock` in one process, verify the second scoped run's execution budget starts only after lock acquisition, and assert that cancelling a waiter releases it cleanly while leaving `lean.lock` acquirable.
2. **Measure the post-#2224 streamed `admin/kernel-replay.lean` on `azure-x64`:**
   - Run `admin/kernel-replay.lean` across `-j` / `--workers` = `1, 2, 3, 4` on the current proof tree inside `sh/subshell.sh`'s capped Linux cgroup v2 scope (`MemoryHigh=32G`, `MemoryMax=40G`, `MemorySwapMax=8G`), recording peak RSS, cgroup `memory.peak`, swap peak, `workingset_refault_file`, memory/IO PSI deltas, and wall time.
   - Check whether `jobs_fitting 6 8 4` / `jobs_fitting 4 11 4` parameters and the measured-figure comments in `admin/prove` should be updated to match the new streamed replay footprint (whichever of this quest and [heavy-kernel-checks](/quest/m0/proof-speed/heavy-kernel-checks.md) lands second refreshes the shared `jobs_fitting` figures and comments).
   - Report scoped (`admin/prove lean <Module>`) and full-kernel runs separately so a green scoped proof is not mistaken for full-replay fleet capacity evidence.
3. **Validate concurrent checkouts end-to-end:**
   - Start two competing checkouts running `sh/subshell.sh prove -- admin/prove lean` simultaneously in `background.slice` on `azure-x64`, and verify a scoped run queued behind a full replay starts its execution budget only after admission and finishes without timing out.
   - Confirm `hold_lean_host` (`lean.lock`) serializes the contending runs cleanly, verify `memory.peak`, swap peak, `workingset_refault_file`, and sibling CI IO PSI stay low, and verify both complete strict verification cleanly.
4. **Close [#1985](https://github.com/kixel-ai/rind/issues/1985) and [#2270](https://github.com/kixel-ai/rind/issues/2270)** with the before/after measurements and admission-vs-execution logs recorded in the PR description.

## Hosts

- linux - requires Linux cgroup v2 measurement and concurrent `kernel_replay` validation on `azure-x64`

## Closes

- [#1985](https://github.com/kixel-ai/rind/issues/1985)
- [#2270](https://github.com/kixel-ai/rind/issues/2270)

## Related

- [Cut the kernel memory of the heaviest Lean proof modules](/quest/m0/proof-speed/heavy-kernel-checks.md) - lowers the single-worker kernel memory floor in the heaviest proof modules
- [Fix kernel-replay scheduling on mixed verdict-cache hits](/quest/m0/proof-speed/kernel-replay-mixed-cache.md) - fixes mixed verdict-cache replay failures observed under multi-checkout runs
- [Proof checks run fast on pushes and dev, with strict full verification on release gates](/quest/m0/proof-speed/README.md) - overarching proof speedup epic
