# [S] Update Lake and kernel replay memory sizing from measured 4-worker peaks

## Goal

Update the Lake elaboration and kernel replay memory sizing formulas and comments in `admin/prove` and `admin/lean_cache.py` to match the measured 4-worker full-manifest peaks on Linux (`azure-x64` under `RIND_PROVE_MAX_MEMORY_GIB=32` / 28 GiB live budget) alongside the existing 1–3 worker replay calibration — confirming single-worker runs fit within a 16 GiB hosted runner and multi-worker runs stay within the 28 GiB live budget — without weakening any statement or skipping any kernel check.

Two Lean jobs already share a host: `hold_lean_host` takes `lean.lock` or `lean-2.lock`, and `admin/memory-budget --lean-slot` admits the second only when both jobs have a memory cap and the host and their slice have room for both to grow to it. A run's time budget starts when it takes its slot, under `just prove`'s longer gate deadline. Keep those, the per-checkout locks, `RIND_PROVE_MAX_MEMORY_GIB=32`, the cap of 4 workers, and `sh/memory-cap.sh`'s 32G/40G/8G.

Non-goals: burning hours of `azure-x64` compute running fresh uncached 1-, 2-, and 3-worker full Lake sweeps or a dedicated queued scoped timing probe once the 4-worker ceiling and prior 1–3 worker calibration already bound memory (trimmed in W8-P7 to unblock [kixel-ai/rind#2958](https://github.com/kixel-ai/rind/pull/2958)), weakening declaration replay or `proofs/KernelReplayFixture.lean` rejection, further single-module kernel memory reductions ([kixel-ai/rind#2298](https://github.com/kixel-ai/rind/pull/2298)), more than two Lean jobs per user, or moving Lean-specific locking into `kixel-ai/quest`.

## Plan

Culprit PR: [kixel-ai/rind#1772](https://github.com/kixel-ai/rind/pull/1772) introduced static `admin/memory-budget` and uncapped `jobs_fitting 6 8`, which selected `-j 17` on a 126 GiB `background.slice` and caused 92–113.7 GiB single-run RSS and 210M page-cache refaults under two concurrent runs ([#1985](https://github.com/kixel-ai/rind/issues/1985)).

Updated 2026-12-22 ([maintainer](https://github.com/kixel-ai/rind/pull/2374#issuecomment-7939867849)): ✅ two concurrent Lean jobs on hosts with enough free memory, one elsewhere, and more only if measurements support it (rejected: measuring first; one per-user lock). [kixel-ai/rind#2374](https://github.com/kixel-ai/rind/pull/2374) landed it with its measurements.

Trimmed 2026-12-26 (W8-P7 adversarial audit): ✅ accept the fresh 4-worker full-manifest Lake (`15.25 GiB` anon, `0` swap) and kernel-replay (`15.45 GiB` anon, `0` swap) ceiling together with the existing 1–3 worker replay calibration to update the worker-sizing formulas (`3 GiB/worker` over `13 GiB` base, capped at 4 workers, retaining the 14 GiB single-worker warning) and close [#1985](https://github.com/kixel-ai/rind/issues/1985) and [#2270](https://github.com/kixel-ai/rind/issues/2270) (rejected: burning 3+ hours of uncached 1–3 worker full Lake runs on `azure-x64` solely to fill intermediate curve cells below an already-measured safe 4-worker ceiling).

1. Update `admin/prove` and `admin/lean_cache.py` worker-sizing formulas (`3 GiB/worker` over `13 GiB` base, cap `4`) and comments from the measured 4-worker ceiling and prior 1–3 worker calibration, keeping the 14 GiB single-worker warning.
2. Verify with `admin/memory-budget-test`, `just check`, and `just ci`, and close [#1985](https://github.com/kixel-ai/rind/issues/1985) and [#2270](https://github.com/kixel-ai/rind/issues/2270).

## Hosts

- linux - measures and verifies `admin/memory-budget-test` on Linux

## Related

- [Proof checks run fast on pushes and dev, with strict full verification on release gates](/quest/m0/proof-speed/README.md) - overarching proof speedup epic
