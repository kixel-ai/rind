# [S] Tighten Lean host-slot admission and memory caps

## Goal

Unlock higher concurrent local Lean agent throughput on shared Linux hosts (after `/quest/m0/proof-speed/kernel-replay-memory-admission.md` lands the 4-worker Lake/replay formula update) by superseding `sh/memory-cap.sh`'s `32G/40G/8G` defaults, `admin/memory-budget`'s `48 GiB / 16 CPUs` per-slot reservation, and `admin/prove_lib/host.py`'s hardcoded 8-slot ceiling with measurement-backed full and scoped `--changed` tiers — including safe escalation to a full-tier scope if a scoped run triggers `check_verdicts() == "rerun"`.

Non-goals: weakening cgroup OOM protection, kernel replay, or `admin/memory-budget-test` invariants; narrowing `hold_lean_host()` or parallelizing post-build checks in `admin/prove_lib/lean.py` (split into [narrow-lean-slot-lifetime-and-parallel-checks](/quest/m0/proof-speed/narrow-lean-slot-lifetime-and-parallel-checks.md)); releasing the Lean slot before `check_verdicts()` without charging its memory; removing `sh/prove.sh`'s preflight checks added in `#3050`; or modifying `kixel-ai/quest`.

## Plan

Evidence from the 2026-12-28 resource-waste and concurrency audit:

- `sh/memory-cap.sh` sets `MemoryHigh=32G`, `MemoryMax=40G`, `MemorySwapMax=8G` for every local proof run, and `admin/memory-budget` (`refusal` and `lean_slot`) charges the full `40 GiB` `memory.max` ceiling per active slot against live headroom while capping slots at `min(len(locks), host_ram // 48 GiB, cpus // 16)` with `len(locks) = 8` (`admin/prove_lib/host.py:hold_lean_host`).
- `kernel-replay-memory-admission.md` already measured 4-worker full-manifest peaks at `15.25 GiB` (Lake) and `15.45 GiB` (kernel replay) with `0` swap — yet every run (including tiny scoped `--changed` PRs) still reserves `48 GiB` and `16 CPUs`, limiting 64–96 GiB hosts to 2 slots and 128-core / 502 GiB hosts to 8 slots.

Implementation guidance:

1. **Measure full vs scoped `--changed` peak RSS and CPU usage:**
   - Profile representative scoped `--changed` runs (touching a single family without `verdicts-full` or `MlDsaRoutines`/`MlKemDecapKey`) alongside the measured full-manifest `15.45 GiB` ceiling on Linux, recording peak anon RSS, swap, and active threads in the PR body.
2. **Right-size `sh/memory-cap.sh`, `admin/memory-budget`, and `admin/prove_lib/host.py` with safe scoped-to-full escalation:**
   - Once `kernel-replay-memory-admission.md` lands, supersede `sh/memory-cap.sh`'s `32G/40G/8G` and `admin/memory-budget`'s `48 GiB / 16 CPUs` / 8-slot ceiling with limits grounded in step 1's measurements (and raise `host.py`'s `range(2, 9)` lock range so 128-core / 502 GiB hosts can use their actual headroom).
   - If introducing a lower scoped `--changed` cap, decide the tier *before* `sh/subshell.sh` / `cap_gate_scope` sets the cgroup `memory.max` (since `cap_gate_scope` only ever lowers limits), and handle `check_verdicts() == "rerun"` (`full_verdicts=True`) by re-launching the rerun in a fresh full-tier scope (or keeping full-tier caps whenever a delta rerun is possible) so an escalated rerun cannot OOM inside a scoped cap.
   - Preserve the `NO_CAP` / `SHARED_CAP` exclusive fallback and ensure older checkouts holding `lean.lock` remain safe.
   - Evaluate whether `sh/prove.sh` can avoid pinning a `quest gate` slot while sleeping on `--lean-slot` (or document the constraint if `quest-gate-*.scope` is required for `cap_gate_scope()`).
3. **Validate:**
   - Extend `admin/memory-budget-test` and `admin/prove-lib-test` for the updated admission formula, slot count > 8, and scoped-to-full rerun handling.
   - Verify with `admin/memory-budget-test`, `admin/prove-lib-test`, `sh/test-subshell.sh`, `just prove lean --changed`, and `just ci`.

## Hosts

- linux - measures cgroup v2 peak RSS and runs `admin/memory-budget-test` on Linux (`azure-x64` or `azure-arm`)

## Required

- [Update Lake and kernel replay memory sizing from measured 4-worker peaks](/quest/m0/proof-speed/kernel-replay-memory-admission.md) - lands the 4-worker Lake/replay formula update first (keeping `32G/40G/8G`), after which this quest supersedes `sh/memory-cap.sh` and slot admission limits with fresh measurements

## Related

- [Narrow Lean host-slot lock lifetime and parallelize post-build checks](/quest/m0/proof-speed/narrow-lean-slot-lifetime-and-parallel-checks.md) - independent `admin/prove_lib/lean.py` lock-lifetime and parallel post-check speedup
- [Split peak-RSS outlier Lean proof modules](/quest/m0/proof-speed/split-peak-rss-lean-modules.md) - lowers the 15 GiB single-worker peak so slot budgets can shrink further
