# [S] Fix admin/prove timeout signal race, Lake/VG lock gaps, and cold-deps slot admission

## Goal

Fix the timeout-cleanup crash ([#3136](https://github.com/kixel-ai/rind/issues/3136)) and multi-worktree concurrency/locking bugs introduced across [#3096](https://github.com/kixel-ai/rind/pull/3096), [#3131](https://github.com/kixel-ai/rind/pull/3131), and [#3148](https://github.com/kixel-ai/rind/pull/3148) in `admin/prove_lib/`, `admin/memory-budget`, `admin/upstream`, and `admin/vg-bytes`:

1. Eliminate the `SIGUSR1` race between `admin/memory-budget --lean-budget` and `admin/prove_lib/host.py:stop_all()` so timed-out Lean runs exit cleanly with status 124 without killing `ps` or leaving `SIGSTOP`-frozen children holding inherited `flock` locks.
2. Guard `lake.lean_packages()` against concurrent multi-worktree restore/save/sweep races now that [#3148](https://github.com/kixel-ai/rind/pull/3148) runs it outside `hold_lean_host()`.
3. Keep cold `lake.lean_deps()` builds (`lake clean`, `lake exe cache get`, `build(["Mathlib", "Aeneas"])`) inside `hold_lean_host()`, `cap_gate_scope`, and `start_lean_budget()`, while keeping fast cache-hit checks pre-slot (including for `RindIsa.Rust`).
4. Hold `host.hold("lake")` around standalone VG builds (`vg.py:62-63` and the unlocked `lean.py:211` `isa.rind_isa()` call — without re-entrantly releasing an already-held `lake` lock inside `isa.rind_isa()` itself) so no concurrent writer mutates `proofs/verified-garbage/.lake/build` during `post_build_checks()` or `lean_cache.py` recovery, and respect `RIND_PROVE_BUILD_THREADS` / `LEAN_NUM_THREADS` and `cap=4` in `post_build_checks()` (`lean.py:357`).
5. Make `admin/upstream:86-87` replace dirty shared cache entries atomically (rename-aside instead of `rm -rf` under concurrent readers) and pass `--locked` in `admin/vg-bytes:145`.

Non-goals: changing Lean kernel replay semantics, modifying `kixel-ai/quest`, or changing `admin/prove_lib/extract.py` / `mbx` target linking (owned by [harden-charon-cache-and-mbx-targets](/quest/m0/proof-speed/harden-charon-cache-and-mbx-targets.md)).

## Plan

Decided 2026-12-29 (maintainer, `/quest-plan` 24h PR audit): ✅ fix the verified signal, locking, and slot-admission bugs from `#3096`/`#3131`/`#3148` in one focused `m0/proof-speed` quest closing [#3136](https://github.com/kixel-ai/rind/issues/3136).

Implementation steps:

1. **Fix `SIGUSR1` timeout cleanup and `SIGSTOP` deadlock (`admin/memory-budget`, `admin/prove_lib/host.py`, `admin/prove_lib/lean.py`):**
   - Resolve the root cause of [#3136](https://github.com/kixel-ai/rind/issues/3136): coordinate `admin/memory-budget:364-368` and `admin/prove_lib/host.py:107-144,297-305` so `memory-budget` stops `owner`'s children *before* signaling `owner` with `SIGUSR1` (or let `admin/prove` own stopping its children on `SIGUSR1`), and enumerate children from `/proc` on Linux rather than spawning a `ps` subprocess that races teardown.
   - Mask `signal.SIGUSR1` alongside `ENDING` inside `host.stop_all()`, wrap `SIGSTOP`/`SIGCONT` in `stop_tree()` in `try/finally` so a signal cannot leave a worker stopped in `T` state holding `flock` locks, add a bounded grace period with `SIGKILL` escalation before `process.wait()`, and terminate `budget` **and reset global `budget = None`** inside `host.release_lean_host()` (`host.py:363-368`) so post-slot `spec_tests`/`model_tests` (`lean.py:394-396`) are not killed by an expired timer and a second `hold_lean_host()` (as on `check_verdicts() == "rerun"`) starts a fresh budget timer instead of skipping `start_lean_budget()`.
2. **Eliminate unlocked Lake/VG/upstream races and cold-deps slot bypasses (`admin/prove_lib/lake.py`, `admin/prove_lib/lean.py`, `admin/prove_lib/vg.py`, `admin/prove_lib/host.py`, `admin/upstream`, `admin/vg-bytes`):**
   - In `admin/prove_lib/lake.py:153-188` (`lean_packages`): skip dotfiles in sweep, guard `stat`/`utime`/`remove` against `FileNotFoundError`, and serialize save/restore/sweep with per-entry `flock` (matching `extract.py:seed_lock`).
   - Split `lake.lean_deps()` (`lean.py:58-68`, `lake.py:124-133`) into a fast pre-slot check (`lean_packages("restore")` + `cached()`), acquiring `hold_lean_host()` (and `cap_gate_scope` / `start_lean_budget()`) before any cold `lake clean` / `cache get` / `build(["Mathlib", "Aeneas"])`. Route `RindIsa.Rust` (`lean.py:187-193`) through `hold_lean_host_after_deps()` too.
   - Acquire `host.hold("lake")` around `lake.build`/`lake.olean_audit` in `admin/prove_lib/vg.py:62-63` and at the unlocked caller `admin/prove_lib/lean.py:211` (NOT inside `isa.rind_isa()` unless `host.hold`/`host.release` is made refcounted first, because `host.hold` is non-reentrant and `lean.py:189` and `bytes.py:90` already hold `lake` across `isa.rind_isa()`), preserving `lean_slot -> lake` lock order.
   - In `admin/prove_lib/lean.py:357` (`post_build_checks`), honor `RIND_PROVE_BUILD_THREADS` / `LEAN_NUM_THREADS` and cap at 4 workers (`host.count("RIND_PROVE_BUILD_THREADS", lambda: host.jobs_fitting(4, 11, 4))`), preserving `.github/workflows/prove.yml:587-598`'s 27 GiB self-hosted budget.
   - In `admin/upstream:86-87`, move any dirty `$entry` aside (`mv "$entry" "$old" && mv "$partial" "$entry"`) instead of running non-atomic `rm -rf -- "$entry"` under concurrent readers, and clean orphaned `.partial` directories in sweep. Pass `--locked` in `admin/vg-bytes:145`.
3. **Validate:**
   - Add regression tests in `admin/prove-lib-test` (reproducing the `SIGUSR1` timeout race, masked `SIGUSR1` during `stop_all`, `budget` termination + reset to `None` so a second `hold_lean_host()` starts a new timer on `rerun`, non-reentrant `lake` lock preservation across `RindIsa.Rust` / `bytes`, concurrent `lean_packages` sweep/restore, cold `lean_deps` taking the Lean slot, and `post_build_checks` thread capping) and `admin/test-lean-cache`.
   - Run `admin/prove-lib-test`, `admin/memory-budget-test`, `admin/test-lean-cache`, `admin/lean-modules-test`, and `just ci`.

## Hosts

- linux - exercises `/proc`, `flock`, `SIGUSR1` timeout cleanup, and `admin/memory-budget-test` on Linux

## Closes

- [#3136](https://github.com/kixel-ai/rind/issues/3136)

## Related

- [Harden Charon extraction cache soundness and remaining mbx target links](/quest/m0/proof-speed/harden-charon-cache-and-mbx-targets.md) - sibling `admin/prove_lib` hardening quest for `#3142` and `#3129`
- [Tighten Lean host-slot admission and memory caps](/quest/m0/proof-speed/tighten-lean-slot-admission-and-lifetime.md) - builds on clean host-slot lifetime and admission invariants
