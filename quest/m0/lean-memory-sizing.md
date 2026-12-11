# [M] Size admin/prove lean concurrency by effective memory budget and bound replay RSS

## Goal

`admin/prove lean` derives default concurrency for Aeneas translations, `lake build` threads, and `admin/kernel-replay.lean` workers from the effective memory budget (minimum of host RAM and active cgroup v2 limit, leaving headroom for `systemd-oomd`, while preserving explicit environment overrides), measures and diagnoses why `kernel-replay` hit ~19 GiB on `wsl` even with 2 workers, lowers that memory floor if practical without weakening full declaration replay or `KernelReplayFixture.lean` rejection, and documents measured per-phase baseline and per-worker RSS in `admin/prove` so plain `admin/prove lean` succeeds reliably under an 18 GiB cgroup cap on a 24 GiB `wsl`-class host without hand-set environment variables.

Non-goals: weakening declaration replay or skipping checks when memory is tight (report the requirement clearly instead), duplicating hosted `prove.yml` `--fast` mode or `.olean` caching ([prove-lean-time-limit](/quest/m0/nightly-green/prove-lean-time-limit.md)), or changing external Rust Lean kernels ([external-lean-kernels](/quest/m2/confidence/external-lean-kernels.md)).

## Plan

Verified on `main`:

- `admin/prove:3198-3204` computes `translation_slots` from `/proc/meminfo` `MemTotal` (or `sysctl -n hw.memsize` on macOS) at 1 per 4 GiB, ignoring cgroup v2 limits (`memory.max` / `memory.high`).
- `admin/prove:1667-1672` (`lake_build`) sets `LEAN_NUM_THREADS` only when `RIND_PROVE_BUILD_THREADS` is set; otherwise Lake defaults to `nproc` (20 threads on `wsl`, killed by `systemd-oomd` under a 12 GiB cgroup cap at 20, 6, and 3 threads).
- `admin/prove:1748` (`kernel_replay`) hardcodes `LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}`, ignoring available memory; on `wsl` (24 GiB host, 18 GiB cgroup cap at `64cdc0a0`, reported in [kixel-ai/rind#1758](https://github.com/kixel-ai/rind/issues/1758)), both 4 workers and 2 workers hit ~19 GiB and were OOM-killed (contrasting with the earlier `8.7 GB` comment at `admin/prove:1747`).
- `admin/kernel-replay.lean:156-200` maps every repo module's `.olean`/`.olean.server`/`.olean.private` (`readModule`), imports external closures (`importModules` at line 197), and spawns all `chunkSize := 16` tasks up front (`IO.asTask` at line 200), each building a `trusted` `Std.HashMap Name ConstantInfo` before calling `env.replay`.

Implementation guidance:

1. **Measure phase peaks on one revision first:**
   - On a Linux host (building on [kixel-ai/rind#1393](https://github.com/kixel-ai/rind/pull/1393)'s per-phase memory measurements), measure process peak RSS, cgroup `memory.peak` (distinguishing anonymous RSS from file/page cache so we confirm whether the ~19 GiB `wsl` peak is replay RSS or cgroup cache), and swap on the same revision for: (a) Aeneas translations, (b) `lake build` at 1, 2, 3, and 4 threads, and (c) `kernel-replay` at 1, 2, and 4 workers.
   - Do not extrapolate `translation_slots`'s 1-per-4-GiB rule directly to Lake or replay; measure first.
2. **Investigate and reduce `kernel-replay`'s memory floor before fitting worker formulas (`admin/kernel-replay.lean`):**
   - Using step 1's measurements, determine what drives replay memory at 1 and 2 workers (such as eagerly mapping all groups' `.olean` parts at once, holding the full `importModules` environment plus all queued `chunkSize := 16` tasks, per-chunk `trusted` map duplication, or Lean allocator retention across chunks).
   - If step 1 confirms a high replay RSS floor and a clean structural fix lowers single-worker and multi-worker peak RSS without changing which declarations are replayed (for example, bounding concurrent chunk submission rather than queueing all tasks at once, releasing per-group module mappings, or replaying chunk-by-chunk with smaller peak working sets), implement it while keeping full declaration replay and the `proofs/KernelReplayFixture.lean` rejection self-test intact, then re-measure 1, 2, and 4 workers.
3. **Effective memory budget helper and default sizing (`admin/prove`):**
   - Add a helper computing the effective memory budget in bytes as the minimum of host RAM (`/proc/meminfo` `MemTotal` on Linux, `sysctl -n hw.memsize` on macOS) and the process's active cgroup v2 memory limit on Linux (walking the cgroup v2 hierarchy from `/proc/self/cgroup` reading `memory.max` and `memory.high` when finite).
   - Apply explicit headroom before deriving default concurrency from the measured per-phase baseline plus per-worker slope so jobs inside `systemd-oomd` cgroups stay below pressure thresholds.
   - Preserve explicit overrides (`RIND_PROVE_TRANSLATIONS`, `RIND_PROVE_BUILD_THREADS`, and `LEAN_NUM_THREADS`), validating positive integers as `translation_slots` already does. This owns `admin/prove`'s default sizing while coexisting cleanly with any explicit `LEAN_NUM_THREADS` override set by workflows (such as [prove-lean-time-limit](/quest/m0/nightly-green/prove-lean-time-limit.md)).
   - If even 1 worker exceeds the detected effective memory budget, emit a clear diagnostic naming the measured single-worker requirement rather than silently skipping checks.
4. **Document and validate:**
   - Record the measured per-phase baselines, per-worker peaks, and resulting sizing formulas in `admin/prove`'s comments (replacing the stale `8.7 GB` note at `admin/prove:1747`).
   - Add unit tests for the cgroup v2 + host RAM budget parser and override precedence (including `max`, hierarchical parent caps, `memory.high` lower than `memory.max`, and invalid override rejection).
   - Verify full `admin/prove lean` (including `KernelReplayFixture.lean` rejection) passes under an 18 GiB cgroup cap (for example, `systemd-run --user --scope -p MemoryMax=18G` or `MemoryHigh` matching `wsl`'s `systemd-oomd` policy) with no hand-set thread variables, and record before/after RSS, cgroup peak, swap, and wall times in the PR body.

## Hosts

- linux - measures cgroup v2 memory limits, `lake build` RSS, and `kernel-replay` peaks under Linux cgroup caps

## Closes

- [#1758](https://github.com/kixel-ai/rind/issues/1758)

## Related

- [Add --fast Lean proof driver, deduplicate translations, and cache hosted Lake builds](/quest/m0/nightly-green/prove-lean-time-limit.md) - hosted `prove.yml` Lean `--fast` mode and `.olean`/translation caching
- [Proof checks run fast on pushes and dev, with strict full verification on release gates](/quest/m0/proof-speed/README.md) - overarching proof speedup epic
- [Independent external Lean kernels re-check every proof](/quest/m2/confidence/external-lean-kernels.md) - separate external Rust kernel verification (out of scope here)
