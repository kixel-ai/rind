# [S] Narrow Lean host-slot lock lifetime and parallelize post-build checks

## Goal

Stop holding a global Lean host slot while waiting on `lake.lean_deps()` and stop running independent single-threaded post-build Lean checks serially in `admin/prove_lib/lean.py`:

- Run `lake.lean_deps()` under `host.hold("lake")` before taking `host.hold_lean_host()` in `prove_all` / `prove_modules`, releasing `lake` before `hold_lean_host()` and re-acquiring `lake` afterward to preserve the established `lean_slot -> lake` lock order across `drop_listings.py`, `vg.py`, and `lean.py`, while keeping `lean_slot` held through `check_verdicts()`.
- Run the independent single-threaded post-build checks (`test-hol-axioms.lean`, `test-hol-axioms-aarch64.lean`, `test-hol-axioms-armv7.lean`, `SimdVectors.lean`, `vg_bridges()`) concurrently via `host.each` (raising on any failure), bounded by `host.jobs_fitting(...)`.

Non-goals: changing `sh/memory-cap.sh`'s `32G/40G/8G` defaults, `admin/memory-budget` slot sizing, or `admin/prove_lib/host.py`'s 8-slot ceiling (owned by [tighten-lean-slot-admission-and-lifetime](/quest/m0/proof-speed/tighten-lean-slot-admission-and-lifetime.md)), or releasing `lean_slot` before `check_verdicts()`.

## Plan

Split from [tighten-lean-slot-admission-and-lifetime](/quest/m0/proof-speed/tighten-lean-slot-admission-and-lifetime.md) on 2026-12-28 so this lock-lifetime and post-check parallelization runs immediately without waiting on [kernel-replay-memory-admission](/quest/m0/proof-speed/kernel-replay-memory-admission.md).

1. **Narrow `hold_lean_host()` start while preserving lock order (`admin/prove_lib/lean.py`):**
   - Run `lake.lean_deps()` under `host.hold("lake")` *before* taking the Lean slot, then release `lake` before calling `host.hold_lean_host()` and re-acquire `lake` afterward so two `admin/prove` invocations in one checkout can never deadlock.
   - Keep `lean_slot` held through `check_verdicts()` (since `lean.py` records up to `12 GiB` across eight verdict workers and slot admission charges growth only for processes holding a slot lock).
2. **Parallelize independent post-build checks (`admin/prove_lib/lean.py`):**
   - Run `test-hol-axioms.lean`, `test-hol-axioms-aarch64.lean`, `test-hol-axioms-armv7.lean`, `SimdVectors.lean`, and `vg_bridges()` concurrently via `host.each` (which raises on failure; never discard `host.together` return values), bounded by `host.jobs_fitting(...)`.
3. **Validate:**
   - Add tests in `admin/prove-lib-test` for two-command lock-order safety in one checkout and a negative test confirming a failing parallel post-build check fails the run.
   - Verify with `admin/prove-lib-test`, `just prove lean --changed`, and `just ci`.

## Hosts

- linux - exercises `admin/prove_lib` locking and Lean checks on Linux (`azure-x64` or `azure-arm`)

## Related

- [Tighten Lean host-slot admission and memory caps](/quest/m0/proof-speed/tighten-lean-slot-admission-and-lifetime.md) - right-sizes `sh/memory-cap.sh`, `admin/memory-budget`, and slot caps once 4-worker sizing lands
- [Update Lake and kernel replay memory sizing from measured 4-worker peaks](/quest/m0/proof-speed/kernel-replay-memory-admission.md) - updates the 4-worker Lake/replay sizing formulas independently
