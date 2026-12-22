# [M] Measure the kernel replay's memory with 1 to 4 workers

## Goal

The kernel replay's memory comments in `admin/prove` match a measured 1–4 worker curve.

Two Lean jobs already share a host, or three where its `rind/lean-slots` file says so: `hold_lean_host` takes one of the slots' locks, and `admin/lean-slot` admits a job beside others only when all have a memory cap and the host and their slice have room for all to grow to it. A run's time budget starts when it takes its slot, under `just prove`'s longer gate deadline. Keep those, the per-checkout locks, `RIND_PROVE_MAX_MEMORY_GIB=32`, the cap of 4 workers, and `sh/memory-cap.sh`'s 32G/40G/8G.

Non-goals: weakening declaration replay or `proofs/KernelReplayFixture.lean` rejection, reducing single modules' kernel memory ([heavy-kernel-checks](/quest/m0/proof-speed/heavy-kernel-checks.md)), more than two Lean jobs per user by default without measurements that support it, or moving Lean-specific locking into `kixel-ai/quest`.

## Plan

Culprit PR: [kixel-ai/rind#1772](https://github.com/kixel-ai/rind/pull/1772) introduced static `admin/memory-budget` and uncapped `jobs_fitting 6 8`, which selected `-j 17` on a 126 GiB `background.slice` and caused 92–113.7 GiB single-run RSS and 210M page-cache refaults under two concurrent runs ([#1985](https://github.com/kixel-ai/rind/issues/1985)).

Updated 2026-12-22 ([maintainer](https://github.com/kixel-ai/rind/pull/2374#issuecomment-7939867849)): ✅ two concurrent Lean jobs on hosts with enough free memory, one elsewhere, and more only if measurements support it (rejected: measuring first; one per-user lock). [kixel-ai/rind#2374](https://github.com/kixel-ai/rind/pull/2374) landed it with its measurements. The maintainer then allowed a third on `azure-x64` as a trial, going back to two if proofs or CI slow down ([kixel-ai/rind#2549](https://github.com/kixel-ai/rind/pull/2549)).

1. **Measure `admin/kernel-replay.lean` with 1, 2, 3 and 4 workers** on `azure-x64` in the capped scope: peak anonymous memory, `memory.peak`, swap, `workingset_refault_file`, memory and IO PSI, and wall time. Set `LEAN_NUM_THREADS` for each: a capped run has at most a 28 GiB live budget, which selects 3. Update `jobs_fitting 6 8 4`, `jobs_fitting 4 11 4` and their comments where they no longer match (whichever of this quest and [heavy-kernel-checks](/quest/m0/proof-speed/heavy-kernel-checks.md) lands second refreshes the shared figures).
2. **Close [#1985](https://github.com/kixel-ai/rind/issues/1985) and [#2270](https://github.com/kixel-ai/rind/issues/2270)** with those measurements and a queued scoped run's admission and execution times.

## Hosts

- linux - measures in a Linux cgroup v2 scope on `azure-x64`

## Closes

- [#1985](https://github.com/kixel-ai/rind/issues/1985)
- [#2270](https://github.com/kixel-ai/rind/issues/2270)

## Related

- [Cut the kernel memory of the heaviest Lean proof modules](/quest/m0/proof-speed/heavy-kernel-checks.md) - lowers the single-worker kernel memory floor in the heaviest proof modules
- [Proof checks run fast on pushes and dev, with strict full verification on release gates](/quest/m0/proof-speed/README.md) - overarching proof speedup epic
