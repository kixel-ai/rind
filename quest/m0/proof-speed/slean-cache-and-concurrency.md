# [S] Sync slean Lake cache through artifacts.kixel.quest and raise slean build concurrency

## Goal

Share `slean`-built `.olean` artifacts across `azure-arm`, `azure-x64`, and CI through `artifacts.kixel.quest` (`admin/lake-cache-sync`) under `slean`'s own toolchain scope, and raise `slean`'s build thread cap in `admin/lean_cache.py` and `.github/workflows/prove.yml` based on measured full-manifest `slean` single-process RSS — cutting cold and incremental `prove / lean` wall times without exceeding the 27 GiB CI / 32 GiB local memory caps or changing stock Lean `kernel-replay` concurrency.

Non-goals: mixing `slean` and stock Lean artifacts in the same cache scope, raising stock Lean's `kernel-replay` worker cap, or replacing `admin/lake-cache-sync` before Lean 4.38 (tracked in [lake-on-demand-cache](/quest/m0/proof-speed/lake-on-demand-cache.md)).

## Plan

Decided 2026-12-28 (maintainer, `/quest-plan`):
- ✅ Sync `slean`'s dedicated Lake cache through `artifacts.kixel.quest` under its own toolchain scope and calibrate `slean` build concurrency separately from stock Lean's multi-process formula (rejected: relying on `vjeux/slean-cdn` or keeping `slean` pinned to stock Lean's 4-thread cap).

Amended 2026-12-29 (maintainer, `/quest-plan` 24h PR audit): ✅ hold this quest until Step 1 of [slean-hybrid-builds](/quest/m0/proof-speed/slean-hybrid-builds.md) (`#3139`) proves zero Mathlib rebuild under `SLEAN_CDN=0` and a large net wall-time win after accounting for the ~210-module stock checker-closure rebuilds (rejected: dropping both `slean` quests immediately; expanding cache sync before `#3139` proves net ROI).

Evidence: on `azure-arm`, 16-thread `slean` peaked at `9.2 GiB` total tree RSS vs stock Lean's `17.6 GiB` because `slean` shares loaded environments inside one multi-threaded process instead of spawning separate `lean` processes.

1. **Extend `admin/lake-cache-sync` for `slean`'s toolchain cache directory:**
   - Teach `admin/lake-cache-sync` to discover, sync, and evict `vjeux--slean---*` Lake cache directories (including retiring old `slean` versions alongside the active pinned scope, e.g. `vjeux--slean---v4.36.0-slean.<ver>`) alongside stock `elan` toolchains, respecting `LAKE_CACHE_SYNC_BUDGET_GIB` and `--prepare-scratch`.
   - Confirm `admin/lake-cache-sync-test` and `sh/dispatch.sh task artifact-cache` pass for both stock and `slean` scopes, and verify cold-worktree cache hits across `azure-x64` and `azure-arm`.
2. **Calibrate `slean` build thread budgets:**
   - Using the full-manifest `slean` RSS measurements from [slean-hybrid-builds](/quest/m0/proof-speed/slean-hybrid-builds.md), update `admin/lean_cache.py`'s `LEAN_NUM_THREADS` formula for `slean` builds and `.github/workflows/prove.yml`'s `RIND_PROVE_BUILD_THREADS` inside the 27 GiB `public-async` / 32 GiB local live budgets (keeping `LEAN_NUM_THREADS=3` / stock `replay.workers()` unchanged for stock `admin/kernel-replay.lean`).
   - Measure before/after `prove / lean` wall time, CPU, and peak RSS on `azure-x64`, refresh the timing comments in `.github/workflows/prove.yml`, and verify with `admin/memory-budget-test` and `just ci`.

## Hosts

- x86_64 - measures full-manifest `slean` build RSS and `prove / lean` wall time on `azure-x64`

## Required

- [Pin slean and run hybrid slean builds with stock Lean replay](/quest/m0/proof-speed/slean-hybrid-builds.md) - establishes the pinned `slean` toolchain scope and full-manifest RSS baseline

## Related

- [Proof checks run fast on pushes and dev, with strict full verification on release gates](/quest/m0/proof-speed/README.md) - overarching proof-speed epic
- [Share Lake builds with on-demand lake cache get/put](/quest/m0/proof-speed/lake-on-demand-cache.md) - retires `admin/lake-cache-sync` once Lean 4.38 ships native on-demand caching
- [Tighten Lean host-slot admission and memory caps](/quest/m0/proof-speed/tighten-lean-slot-admission-and-lifetime.md) - governs stock Lean's `kernel-replay` worker budget and slot admission
