# [M] Tighten Lean host-slot admission, memory caps, and lock lifetime

## Goal

Unlock higher concurrent local Lean agent throughput on shared Linux hosts (after `/quest/m0/proof-speed/kernel-replay-memory-admission.md` lands the 4-worker Lake/replay formula update) by:

- Narrowing the start of `host.hold_lean_host()` in `admin/prove_lib/lean.py` (`prove_all` / `prove_modules`) so a run runs `lake.lean_deps()` before taking a global Lean slot (while preserving the strict lock order: release `lake` before `hold_lean_host()`, then re-acquire `lake` after it), keeping the Lean slot held through `check_verdicts()` so its multi-GiB dependency-graph workers remain accounted for by slot admission.
- Parallelizing the independent single-threaded post-build `lake.lean` checks (`test-hol-axioms.lean`, `test-hol-axioms-aarch64.lean`, `test-hol-axioms-armv7.lean`, `SimdVectors.lean`, `vg_bridges()`) using `host.each` (or raising on every error returned by `host.together`).
- Superseding `sh/memory-cap.sh`'s `32G/40G/8G` defaults, `admin/memory-budget`'s `48 GiB / 16 CPUs` per-slot reservation, and `admin/prove_lib/host.py`'s hardcoded 8-slot ceiling with measurement-backed full and scoped `--changed` tiers — including safe escalation to a full-tier scope if a scoped run triggers `check_verdicts() == "rerun"`.

Non-goals: weakening cgroup OOM protection, kernel replay, or `admin/memory-budget-test` invariants; releasing the Lean slot before `check_verdicts()` without charging its memory; removing `sh/prove.sh`'s preflight checks added in `#3050`; or modifying `kixel-ai/quest`.

## Plan

Evidence from the 2026-12-28 resource-waste and concurrency audit:

- `sh/memory-cap.sh` sets `MemoryHigh=32G`, `MemoryMax=40G`, `MemorySwapMax=8G` for every local proof run, and `admin/memory-budget` (`refusal` and `lean_slot`) charges the full `40 GiB` `memory.max` ceiling per active slot against live headroom while capping slots at `min(len(locks), host_ram // 48 GiB, cpus // 16)` with `len(locks) = 8` (`admin/prove_lib/host.py:hold_lean_host`).
- `kernel-replay-memory-admission.md` already measured 4-worker full-manifest peaks at `15.25 GiB` (Lake) and `15.45 GiB` (kernel replay) with `0` swap — yet every run (including tiny scoped `--changed` PRs) still reserves `48 GiB` and `16 CPUs`, limiting 64–96 GiB hosts to 2 slots and 128-core / 502 GiB hosts to 8 slots.
- `admin/prove_lib/lean.py` (`prove_all`) currently takes `hold_lean_host()` before `lake.lean_deps()` (holding a 40 GiB slot even while waiting on `lean-deps.lock` or git/hardlink I/O) and runs `test-hol-axioms*.lean`, `SimdVectors.lean`, and `vg_bridges()` serially.

Implementation guidance:

1. **Measure full vs scoped `--changed` peak RSS and CPU usage:**
   - Profile representative scoped `--changed` runs (touching a single family without `verdicts-full` or `MlDsaRoutines`/`MlKemDecapKey`) alongside the measured full-manifest `15.45 GiB` ceiling on Linux, recording peak anon RSS, swap, and active threads in the PR body.
2. **Narrow `hold_lean_host()` start while preserving lock order, and parallelize post-build checks (`admin/prove_lib/lean.py`):**
   - Run `lake.lean_deps()` under `host.hold("lake")` *before* taking the Lean slot, then **release `lake` before calling `host.hold_lean_host()`** and re-acquire `lake` afterward — preserving the established `lean_slot` -> `lake` lock order (`drop_listings.py`, `vg.py`, `lean.py`) so two `admin/prove` invocations in one checkout can never deadlock.
   - Keep `lean_slot` held through `check_verdicts()` (since `lean.py` records up to `12 GiB` across eight verdict workers and slot admission charges growth only for processes holding a slot lock).
   - Run the independent single-threaded checks (`test-hol-axioms.lean`, `test-hol-axioms-aarch64.lean`, `test-hol-axioms-armv7.lean`, `SimdVectors.lean`, `vg_bridges()`) concurrently via `host.each` (which raises on failure; never discard `host.together` return values), bounded by `host.jobs_fitting(...)`. Add a negative test in `admin/prove-lib-test` confirming a failing parallel check fails the run.
3. **Right-size `sh/memory-cap.sh`, `admin/memory-budget`, and `admin/prove_lib/host.py` with safe scoped-to-full escalation:**
   - Once `kernel-replay-memory-admission.md` lands, supersede `sh/memory-cap.sh`'s `32G/40G/8G` and `admin/memory-budget`'s `48 GiB / 16 CPUs` / 8-slot ceiling with limits grounded in step 1's measurements (and raise `host.py`'s `range(2, 9)` lock range so 128-core / 502 GiB hosts can use their actual headroom).
   - If introducing a lower scoped `--changed` cap, decide the tier *before* `sh/subshell.sh` / `cap_gate_scope` sets the cgroup `memory.max` (since `cap_gate_scope` only ever lowers limits), and handle `check_verdicts() == "rerun"` (`full_verdicts=True`) by re-launching the rerun in a fresh full-tier scope (or keeping full-tier caps whenever a delta rerun is possible) so an escalated rerun cannot OOM inside a scoped cap.
   - Preserve the `NO_CAP` / `SHARED_CAP` exclusive fallback and ensure older checkouts holding `lean.lock` remain safe.
   - Evaluate whether `sh/prove.sh` can avoid pinning a `quest gate` slot while sleeping on `--lean-slot` (or document the constraint if `quest-gate-*.scope` is required for `cap_gate_scope()`).
4. **Validate:**
   - Extend `admin/memory-budget-test` and `admin/prove-lib-test` for the updated admission formula, slot count > 8, two-command lock-order safety in one checkout, scoped-to-full rerun handling, and failing parallel check propagation.
   - Verify with `admin/memory-budget-test`, `admin/prove-lib-test`, `sh/test-subshell.sh`, `just prove lean --changed`, and `just ci`.

## Hosts

- linux - measures cgroup v2 peak RSS and runs `admin/memory-budget-test` on Linux (`azure-x64` or `azure-arm`)

## Required

- [Update Lake and kernel replay memory sizing from measured 4-worker peaks](/quest/m0/proof-speed/kernel-replay-memory-admission.md) - lands the 4-worker Lake/replay formula update first (keeping `32G/40G/8G`), after which this quest supersedes `sh/memory-cap.sh` and slot admission limits with fresh measurements

## Related

- [Split peak-RSS outlier Lean proof modules](/quest/m0/proof-speed/split-peak-rss-lean-modules.md) - lowers the 15 GiB single-worker peak so slot budgets can shrink further
