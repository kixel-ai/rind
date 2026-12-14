# [M] Coordinate and resize kernel_replay memory admission across capped Linux cgroups

## Goal

`admin/prove`'s Lean phases (starting with `kernel_replay`) coordinate across concurrent checkouts sharing a Linux cgroup v2 memory cap, size worker counts from live ancestor headroom plus a re-measured worker cap on the current proof tree, and complete full strict verification without page-cache refault thrashing or weakening the non-cgroup path.

Non-goals: weakening declaration replay or `proofs/KernelReplayFixture.lean` rejection, changing macOS/Windows/uncapped Linux sizing paths, reducing individual Lean proof modules' kernel memory ([heavy-kernel-checks](/quest/m0/proof-speed/heavy-kernel-checks.md)), or moving replay admission upstream into `kixel-ai/quest`.

## Plan

Culprit PR: [kixel-ai/rind#1772](https://github.com/kixel-ai/rind/pull/1772) introduced `admin/memory-budget` and `admin/prove`'s `jobs_fitting 6 8` formula when `proofs/` had 1,311 `.lean` files (1,616 on `main`, +23%). Verified on `main`:

- `admin/memory-budget` (`host_ram`, `cgroup_limits`) returns the static minimum of `MemTotal` and finite ancestor `memory.max`/`memory.high`, ignoring live `memory.current` and active working set in the capping slice.
- `admin/prove` computes `memory_gib` once at startup (`admin/prove:252`, `budget * 7 / 8 / 2^30`), never re-samples live headroom before `lake_build` (`admin/prove:1766-1769`, `jobs_fitting 4 11`) or `kernel_replay` (`admin/prove:1801-1856`, `jobs_fitting 6 8`), and `jobs_fitting` (`admin/prove:254-257`) caps only at `$(nproc)`.
- `hold lake` (`admin/prove:656-663`, `admin/prove:5482`) locks `$out/lake.lock` per worktree, so concurrent checkouts in a shared slice (such as `background.slice` or `ci-async.slice`) run `kernel_replay` simultaneously and each claim 100% of the static cap.
- On a 64-vCPU / 251 GiB host under a 126 GiB `memory.high` slice ([kixel-ai/rind#1985](https://github.com/kixel-ai/rind/issues/1985)), `jobs_fitting 6 8` selected `-j 17`; one replay process grew to 92.3 GiB RSS and then 113.7 GiB after 66 minutes, while two concurrent runs (34 workers) pinned `memory.current` at 126 GiB (122.8 GiB anon + 34.4 GiB zram swap), shrank slice `file` page cache to 16.4 MiB, drove 210M `workingset_refault_file` and ~182-193 MB/s NVMe reads (89.6% slice IO PSI, 23-29% IO PSI bleed into sibling CI containers), and livelocked without crossing `systemd-oomd`'s 50% memory-PSI threshold.
- `admin/kernel-replay.lean` maps every module's `.olean`/`.olean.server`/`.olean.private` upfront (`readModule`, `admin/kernel-replay.lean:36-56`, `160-169`) and submits all `chunkSize := 16` (`admin/kernel-replay.lean:70`) tasks up front via `IO.asTask` (`admin/kernel-replay.lean:210-216`), each building a `trusted` map and replaying `newConstants` (`replayChunk`, `admin/kernel-replay.lean:114-130`).

Decided 2026-12-13 (maintainer, `/quest-import`): ✅ serialize `kernel_replay` per capping Linux cgroup v2 slice (leaving macOS, Windows, and uncapped Linux hosts untouched), re-sample live ancestor headroom (accounting for active working set and page-cache margin) right before `kernel_replay` (and `lake_build`), and re-measure `-j 1, 2, 4, 8, ...` on the current proof tree (checking `admin/kernel-replay.lean` chunk/memory retention too) to set a measured worker cap and updated `jobs_fitting` parameters, with fake-tree unit tests in `admin/memory-budget-test` and live single-vs-concurrent validation (cgroup peak, swap, refault, PSI deltas, wall time) (rejected: atomic slice-level memory reservation ledger, which adds state/cleanup complexity over serialization; capping `-j` plus live headroom without cross-checkout locking, since simultaneous starts in `background.slice` or `ci-async.slice` can read the same free headroom and collide; moving admission upstream to `kixel-ai/quest`, since `quest gate` neither fixes single-run 113.7 GiB `-j 17` sizing nor covers ungated runs and `prove.yml`).

Implementation steps:

1. **Measure current proof tree and inspect `admin/kernel-replay.lean`:**
   - Measure `kernel_replay` across `-j 1, 2, 4, 8, ...` (until wall-time scaling flattens or memory climbs sharply) on the current proof tree in a capped Linux cgroup v2 scope, recording peak RSS, cgroup `memory.peak`, swap peak, `workingset_refault_file`, memory/IO PSI deltas, and wall time.
   - Check whether `admin/kernel-replay.lean`'s eager `.olean` mapping, upfront submission of all `chunkSize := 16` tasks, or cross-chunk retention drives the 113.7 GiB RSS at high `-j`; land any clean structural memory reduction that preserves full declaration replay and `proofs/KernelReplayFixture.lean` rejection, then re-measure.
   - Derive updated `jobs_fitting` base/per-worker parameters and an explicit maximum worker cap for `kernel_replay` (and verify `lake_build`'s current `jobs_fitting 4 11` parameters against live runs), updating the measured-figure comments in `admin/prove`.
2. **Add cgroup v2 slice identification and live headroom to `admin/memory-budget`:**
   - Extend `admin/memory-budget` (preserving `--root <dir>` and keeping macOS, Windows, and uncapped Linux output unchanged) to identify the tightest finite capping Linux cgroup v2 ancestor path and compute live available headroom from that ancestor's limit, live usage (`memory.current` / `memory.stat` active working set, excluding reclaimable clean file cache that does not thrash, while reserving explicit page-cache margin so slice `file` cache cannot collapse).
   - Keep `admin/dalek-test`, `admin/lean-modules-test`, and `admin/prove`'s `result_key lean` (`admin/prove:5475`) consistent with any CLI or file changes.
3. **Serialize `kernel_replay` per capping slice and re-sample headroom in `admin/prove`:**
   - On Linux when a finite cgroup v2 cap is active, take a cross-checkout `flock` keyed on the canonical capping ancestor cgroup path (stored in a shared per-user/host runtime or cache lock directory so process exit/crash releases it automatically) around `kernel_replay`, leaving macOS, Windows, and uncapped Linux hosts unlocked across checkouts.
   - Re-sample live headroom right before `lake_build` and (after acquiring the slice lock) right before `kernel_replay`, applying the updated `jobs_fitting` parameters and measured `kernel_replay` worker cap while preserving explicit positive-integer overrides (`LEAN_NUM_THREADS`, `RIND_PROVE_BUILD_THREADS`, `RIND_PROVE_TRANSLATIONS`).
   - Keep full strict verification: if live headroom after acquiring the lock is still below the measured single-worker peak, emit a clear diagnostic naming the required vs. available headroom and run 1 worker rather than silently skipping `kernel_replay`.
4. **Test and validate:**
   - Extend `admin/memory-budget-test` with fake-tree unit tests covering capping ancestor selection, live `memory.current`/`memory.stat` headroom and page-cache margin accounting, uncapped/non-cgroup passthrough, and cross-checkout slice-lock serialization and release.
   - Run live Linux cgroup v2 validation comparing a single `admin/prove lean` run against two competing checkouts started simultaneously in the same capped slice, recording cgroup `memory.peak`, swap, `workingset_refault_file`, memory/IO PSI deltas, and wall time to confirm serialization prevents thrashing while completing full strict verification.

## Hosts

- linux - requires Linux cgroup v2 measurement, slice-lock serialization, and concurrent `kernel_replay` validation

## Closes

- [#1985](https://github.com/kixel-ai/rind/issues/1985)

## Related

- [Cut the kernel memory of the heaviest Lean proof modules](/quest/m0/proof-speed/heavy-kernel-checks.md) - lowers the single-worker kernel memory floor in the heaviest proof modules
- [Check the Lean proofs on a self-hosted runner](/quest/m0/nightly-green/prove-lean-time-limit.md) - runs `admin/prove lean` inside `ci-async.slice` on self-hosted `public-async` runners
- [Proof checks run fast on pushes and dev, with strict full verification on release gates](/quest/m0/proof-speed/README.md) - overarching proof speedup epic
