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

1. **Measure current proof tree and investigate the `admin/kernel-replay.lean` RSS regression first:**
   - Measure `kernel_replay` across `-j 1, 2, 4, 8, ...` (until wall-time scaling flattens or memory climbs sharply) on the current proof tree in a capped Linux cgroup v2 scope, recording peak RSS, cgroup `memory.peak`, swap peak, `workingset_refault_file`, memory/IO PSI deltas, and wall time.
   - Investigate why `-j 17` reached 113.7 GiB vs. [kixel-ai/rind#1772](https://github.com/kixel-ai/rind/pull/1772)'s 25 GiB at 32 workers on +23% more modules (structural lazy/streaming chunk loading in `admin/kernel-replay.lean` is owned by [verdict-cache-and-streaming-replay](/quest/m0/proof-speed/verdict-cache-and-streaming-replay.md) so the two quests do not rewrite the same loop; measure against whichever state of `admin/kernel-replay.lean` is on `main`).
   - Derive updated `jobs_fitting` base/per-worker parameters and an explicit maximum worker cap for `kernel_replay` (and verify `lake_build`'s current `jobs_fitting 4 11` parameters against live runs), updating the measured-figure comments in `admin/prove` (whichever of this quest and [heavy-kernel-checks](/quest/m0/proof-speed/heavy-kernel-checks.md) lands second re-measures and refreshes the shared `jobs_fitting` figures and comments).
2. **Add all-ancestor live headroom and capping-slice paths to `admin/memory-budget`:**
   - Extend `admin/memory-budget` (preserving `--root <dir>` and keeping macOS, Windows, and uncapped Linux output unchanged) to walk every finite capping Linux cgroup v2 ancestor, returning both their canonical paths (in root-to-leaf order for deadlock-free locking) and the minimum live headroom across all of them.
   - Reuse `admin/prove:252`'s existing `7/8` margin (leaving 1/8 of each cap reserved for page cache and `systemd-oomd` headroom) by computing `min((limit * 7 / 8) - non_reclaimable)` over every finite capping ancestor from `memory.stat` (e.g., `anon + shmem + slab_unreclaimable` or `memory.current - inactive_file`), avoiding a second overlapping page-cache-margin knob.
   - Keep `admin/dalek-test`, `admin/lean-modules-test`, and `admin/prove`'s `result_key lean` (`admin/prove:5475`) consistent with any CLI or file changes.
3. **Serialize heavy Lean phases per capping slice and re-sample headroom in `admin/prove`:**
   - On Linux when finite cgroup v2 caps are active, acquire cross-checkout `flock`s keyed on each finite capping ancestor path in root-to-leaf order (in a shared per-user/host runtime or cache lock directory so process exit/crash releases them automatically) across the heavy Lean section matching `hold lake` (`admin/prove:5482-5540`: `arm_pilot`, `lake_build`, and `kernel_replay`, as well as scoped `lake_build` at `admin/prove:5407-5411` and standalone `arm_pilot` at `admin/prove:2457-2461`), so a sibling checkout's `lake_build` or `arm_pilot` cannot sample low startup RSS and collide with an active `kernel_replay` or `lake_build`. Leave macOS, Windows, and uncapped Linux hosts unlocked across checkouts.
   - Pass a sized `-j` in `arm_pilot` (`admin/prove:2454`, which currently invokes `kernel-replay.lean` without `-j`), and re-sample live headroom while holding the slice lock right before `lake_build` and right before `kernel_replay`, applying the updated `jobs_fitting` parameters and measured `kernel_replay` worker cap while preserving explicit positive-integer overrides (`LEAN_NUM_THREADS`, `RIND_PROVE_BUILD_THREADS`, `RIND_PROVE_TRANSLATIONS`).
   - Update the existing single-worker warning at `admin/prove:1852-1854` (rather than adding a second check) to compare the re-measured single-worker peak against live headroom sampled after taking the lock, still running 1 worker so full strict verification is never skipped.
4. **Test and validate:**
   - Extend `admin/memory-budget-test` with deterministic fake-tree unit tests covering multi-ancestor cap discovery, root-to-leaf lock-path selection, minimum live headroom across nested caps using `memory.stat` and the `7/8` margin, uncapped/non-cgroup passthrough, and positive-integer override checks.
   - Run live Linux cgroup v2 validation comparing a single `admin/prove lean` run against two competing checkouts started simultaneously in the same capped slice, verifying cross-checkout `flock` serialization and recording cgroup `memory.peak`, swap, `workingset_refault_file`, memory/IO PSI deltas, and wall time to confirm full strict verification completes without page-cache refault thrashing.

## Hosts

- linux - requires Linux cgroup v2 measurement, slice-lock serialization, and concurrent `kernel_replay` validation

## Closes

- [#1985](https://github.com/kixel-ai/rind/issues/1985)

## Related

- [Cut the kernel memory of the heaviest Lean proof modules](/quest/m0/proof-speed/heavy-kernel-checks.md) - lowers the single-worker kernel memory floor in the heaviest proof modules
- [Check the Lean proofs on a self-hosted runner](/quest/m0/nightly-green/prove-lean-time-limit.md) - runs `admin/prove lean` inside `ci-async.slice` on self-hosted `public-async` runners
- [Proof checks run fast on pushes and dev, with strict full verification on release gates](/quest/m0/proof-speed/README.md) - overarching proof speedup epic
