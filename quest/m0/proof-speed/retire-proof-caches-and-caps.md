# [M] Retire temporary proof/CI caches, timeout checkpoints, and thread/memory caps once root causes are fast

## Goal

After the proof speedups land, remeasure cold `admin/prove --no-verdict-cache lean` and local shell startup on `azure-x64`. Remove temporary caches and timeout handling where measured costs permit it. Recalculate safe concurrency from peak memory under load.

Specifically, audit and retire (or recalibrate to measured hardware limits):
1. **CI-only partial-verdict timeout checkpointing (`#3294`):** Once cold uncached `prove / lean` finishes under **60 minutes** on `azure-x64` (≥6× headroom inside GitHub Actions' 360-minute limit), delete the CI-only `partial` cache save/restore steps in `.github/actions/prove/action.yml` and the `RIND_PROVE_STOP_AT` timer and its timeout handling in the workflow and action, while **preserving** `admin/kernel-replay.lean:30-34`'s per-module completion markers that local interrupted runs rely on (`classify-and-bound-local-prove-failures.md:33`).
2. **Extra per-tool pass-cache layers (`#3305`):** Once batched single-`LEAN_PATH` `PIN_CHECK` and `admin/check-bv-lrat` run over trimmed `.olean` closures in seconds/low-minutes, delete redundant pass-marker cache layers that duplicate `kernel-replay` invalidation complexity (keeping the batched single-`LEAN_PATH` driver).
3. **`sh/subshell.sh` Nix env cache (`#3325`)**. The weekly sample counts 2,861 invocations. How many share a caller or shell is unknown. Retire the disk cache and GC roots when bypassing them no longer measurably slows the observed command mix, including independent top-level invocations.
4. **Concurrency and memory limits (`.github/workflows/prove.yml:603-617`, `sh/memory-cap.sh`, `admin/memory-budget`):** Recalibrate `.github/workflows/prove.yml`'s current measured pins (`LEAN_NUM_THREADS=6`, `RIND_PROVE_BUILD_THREADS=6`, `RIND_PROVE_SLEAN_THREADS=8`, `RIND_PROVE_TRANSLATIONS=12`, sized for the 25.6 GiB per-runner share of 128 GiB across five async runners) and local slot budgets (`sh/memory-cap.sh`, `admin/memory-budget`) from post-root-cause anonymous peak RSS measurements so runners use the full concurrency that fits safely inside their real 25.6 GiB memory share.

Exit criteria: before/after cold uncached `admin/prove --no-verdict-cache lean` wall time (confirmed `< 60 minutes` on `azure-x64` before retiring Item 1), peak anonymous RSS vs the 25.6 GiB per-runner share, core utilization, and deleted LOC are recorded in the PR body; every retired crutch is cleanly deleted with its dead tests/docs; strict proof verification soundness (`admin/prove lean`, `admin/prove bytes`, negative tests, `just ci`) passes unchanged.

Non-goals: deleting per-module replay markers in `admin/kernel-replay.lean` needed for local interrupted runs, weakening weekly `mode: full` or pre-release strictness, removing `quest gate` OOM protection where real memory pressure remains, touching `#3323`'s narrow `hol-axioms` tool-identity key (a clean fix, not a temporary crutch), or duplicating `admin/lake-cache-sync` retirement on Lean 4.38 in [lake-on-demand-cache](/quest/m4/lake-on-demand-cache.md).

## Plan

Decided 2027-01-01 (Maintainer, `/quest-plan` root-causes & physics-limits audit): ✅ give temporary cache/timeout/cap stopgaps (`#3294` CI partial-checkpointing, `#3305` pass caches, `#3325` Nix env cache, `#3255` bounds) an explicit deletion trigger via this quest rather than letting temporary crutches harden into permanent infrastructure (rejected: leaving layered caches and caps permanently; deleting stopgaps before root-cause proof speedups land).

Implementation steps:

1. **Measure cold uncached post-root-cause baseline on `azure-x64`:**
   - Start each trial in a clean disposable checkout with empty generated outputs, `.tmp/prove` and Lake build directories (including dependencies). For each trial, give `admin/prove` a fresh private `XDG_CACHE_HOME` with `rind/locks` symlinked to the host’s original `rind/locks` so scheduling stays shared. Verify `$XDG_CACHE_HOME/rind/lake-local/` is absent or empty before starting. It holds both the stock toolchain and its versioned slean sibling. The driver overrides `LAKE_CACHE_DIR`. Disable artifact restores and set `RIND_PROVE_NO_TRANSLATION_CACHE=1` to skip local and remote translation reads. Keep the pinned tools and sources fixed. Never clear shared caches.
   - On `azure-x64` (the full-coverage x86_64 Linux host; non-x86_64 hosts skip x86_64-only checks), measure cold uncached `admin/prove --no-verdict-cache lean`: `slean` build wall time, `PIN_CHECK` batched wall time, `check-bv-lrat` batched wall time, `kernel-replay` wall time, peak anonymous RSS per stage, and effective CPU core utilization.
   - Check concurrent cgroup peaks including file and kernel memory, runner overhead and host reserve. Treat the equal share as an upper bound. Compare peak anonymous RSS against the actual **25.6 GiB per-runner memory share** (128 GiB / 5 async runners) on `azure-x64` to compute the true safe thread counts for `.github/workflows/prove.yml:603-617` and local `sh/memory-cap.sh` / `admin/memory-budget` slots.
2. **Delete crutches whose root cause is now fast:**
   - Once cold uncached `prove / lean` finishes under **60 minutes** on `azure-x64`, delete the CI-only `partial` cache save/restore steps in `.github/actions/prove/action.yml` and the `RIND_PROVE_STOP_AT` timer and its timeout handling in the workflow and action (keeping `admin/kernel-replay.lean:30-34`'s per-module markers intact for local runs).
   - Delete redundant `PIN_CHECK` and `check-bv-lrat` pass-marker cache layers if batched single-`LEAN_PATH` execution finishes in seconds/low-minutes cleanly.
   - Trace parent command and shell name at `sh/subshell.sh` from `justfile`, `sh/prove.sh` and `sh/tasks/*`. Count nested, sibling and independent entries separately. Time `nix develop .#<shell> --command true` with dependencies installed and compare representative commands with and without the bridge. Separate gate wait from startup and payload. Batch repeated same-shell work only where the environment and isolation match. For independent entries, profile and reduce flake evaluation and shell-hook costs directly. Repeat paired trials, report startup and frequency-weighted end-to-end times with run-to-run spread, and apply Item 3 even if no nesting exists.
   - Recalibrate `.github/workflows/prove.yml`, `admin/prove_lib/replay.py`, `admin/memory-budget`, and `sh/memory-cap.sh` to measured post-diet anonymous RSS within the 25.6 GiB per-runner budget.
3. **Verify and report:**
   - Confirm full uncached `admin/prove --no-verdict-cache lean`, `admin/prove-lib-test`, `sh/test-subshell.sh`, `admin/memory-budget-test`, and `just ci` pass cleanly.
   - Record before/after cold wall times, peak anonymous RSS, core utilization, and deleted LOC in the PR body.

## Hosts

- linux - measures cgroup anonymous RSS, core utilization, `sh/subshell.sh`, and uncached `admin/prove lean`
- x86_64 - runs full uncached `admin/prove --no-verdict-cache lean` on `azure-x64`

## Required

- [Drop public Mathlib.Tactic umbrellas and trim transitive Mathlib imports](/quest/m0/proof-speed/drop-mathlib-tactic-and-trim-imports.md) - trims transitive `.olean` bloat
- [Replace slow decide +kernel reductions in MlDsaSeed and top replay hotspots](/quest/m0/proof-speed/replace-mldsa-seed-decide-kernel.md) - eliminates the ~1,900 CPU-s `MlDsaSeed` replay bottleneck
- [Factor target-independent mid/high proofs out of copies.toml duplication](/quest/m0/proof-speed/factor-copies-toml-shared-proofs.md) - shares proof work across one to three extra copies per listed module
- [Profile per-module kernel-replay term blowups after per-module replay lands](/quest/m0/proof-speed/profile-kernel-replay-term-blowup.md) - shrinks `ChaCha20Poly1305Rounds4` / `VgAes` / `Rsaz*` / bignum term blowups
- [Prune unused declarations from kept VG modules and measure final prove lean times](/quest/m0/proof-speed/prune-vg-proofs/trim-unused-vg-declarations.md) - shrinks kept `VerifiedGarbage/` `.olean` footprint
- [Eliminate repeated lake env startups and per-module .olean reloads across Lean replay and audits](/quest/m0/proof-speed/eliminate-replay-lake-env-and-olean-reloads.md) - lands the `#3305` pass caches before this quest audits/retires them
- [Cache subshell dev environments as a bridge and deduplicate just check](/quest/m0/ci-speed/cache-subshell-env-and-dedup-local-check.md) - lands the `#3325` Nix env cache bridge before this quest retires it
- [Classify and bound local prove failure burn and VG/HOL concurrency](/quest/m0/proof-speed/classify-and-bound-local-prove-failures.md) - settles `#3255` local bounds before this quest recalibrates them

## Related

- [Proof checks run fast on pushes and dev, with strict full verification on release gates](/quest/m0/proof-speed/README.md) - parent proof-speed epic
- [Speed up CI, caching, and merge-queue tail latency](/quest/m0/ci-speed/README.md) - tracks the `#3325` stopgap retired here
- [Share Lake builds with on-demand lake cache get/put](/quest/m4/lake-on-demand-cache.md) - retires `admin/lake-cache-sync` once Lean 4.38 lands
- [Consolidate and shrink the 118k-LOC admin/ verification tooling tree](/quest/m4/prune-admin-tooling.md) - companion `admin/` deletion sweep
