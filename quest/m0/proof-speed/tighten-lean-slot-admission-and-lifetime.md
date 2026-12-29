# [S] Tighten Lean host-slot admission and memory caps

## Goal

Update Lake elaboration and kernel-replay worker-sizing formulas in `admin/prove_lib/{lake,replay,host}.py` and `admin/lean_cache.py` (folding in the former `kernel-replay-memory-admission` formula refresh) and supersede `sh/memory-cap.sh`'s `32G/40G/8G` defaults, `admin/memory-budget`'s `48 GiB / 16 CPUs` per-slot reservation, and `admin/prove_lib/host.py`'s hardcoded 8-slot ceiling with measurement-backed full and scoped `--changed` tiers — including safe escalation to a full-tier scope if a scoped run triggers `check_verdicts() == "rerun"`.

Non-goals: weakening cgroup OOM protection, kernel replay, or `admin/memory-budget-test` invariants; narrowing `hold_lean_host()` or parallelizing post-build checks (already landed in [#3148](https://github.com/kixel-ai/rind/pull/3148); remaining lock/signal bugs owned by [harden-prove-signals-and-locks](/quest/m0/proof-speed/harden-prove-signals-and-locks.md)); releasing the Lean slot before `check_verdicts()` without charging its memory; removing `sh/prove.sh`'s preflight checks added in `#3050`; or modifying `kixel-ai/quest`.

## Plan

Collapsed `kernel-replay-memory-admission.md` into this quest on 2026-12-29 (maintainer, `/quest-plan` 24h PR audit) because [#3132](https://github.com/kixel-ai/rind/pull/3132) (`Split ML-KEM and ML-DSA proofs`) and [#3087](https://github.com/kixel-ai/rind/pull/3087) (retiring `Axioms.lean` monoliths) materially lowered actual peaks — warm-import peaks in `#3132` measured `1.48–1.93 GiB` build, `5.93–6.63 GiB` single-worker replay, and `8.70 GiB` 4-worker combined replay, superseding the older `15.25–15.45 GiB` baseline and closing the two-stage bottleneck. (The older issues `#1985` and `#2270` referenced by `kernel-replay-memory-admission.md` are already closed on GitHub, so no `## Closes` entries are needed.)

Evidence from the 2026-12-28/29 resource-waste and concurrency audits:

- `sh/memory-cap.sh` sets `MemoryHigh=32G`, `MemoryMax=40G`, `MemorySwapMax=8G` for every local proof run, and `admin/memory-budget` (`refusal` and `lean_slot`) charges the full `40 GiB` `memory.max` ceiling per active slot against live headroom while capping slots at `min(len(locks), host_ram // 48 GiB, cpus // 16)` with `len(locks) = 8` (`admin/prove_lib/host.py:hold_lean_host`).
- `admin/prove_lib/lake.py:31-33` and `admin/prove_lib/replay.py:30-34` still cite pre-`#3132` `15 GiB` / `11.3 GiB` `MlDsaRoutines` peaks and charge `48 GiB` and `16 CPUs` per slot, limiting 64–96 GiB hosts to 2 slots and 128-core / 502 GiB hosts to 8 slots.

Implementation guidance:

1. **Measure post-`#3087`/`#3132` full vs scoped `--changed` peak RSS and CPU usage:**
   - Profile a full-manifest 4-worker Lake + kernel-replay run and representative scoped `--changed` runs (touching a single family without `verdicts-full` or `MlDsaRoutines`/`MlKemDecapKey`) on Linux, recording peak anon RSS, swap, and active threads in the PR body (confirming single-worker runs fit within 16 GiB hosted runners and multi-worker runs stay within CI's live budget).
2. **Update worker-sizing formulas, `sh/memory-cap.sh`, `admin/memory-budget`, and `admin/prove_lib/host.py` with safe scoped-to-full escalation:**
   - Refresh the Lake elaboration and kernel-replay worker-sizing formulas and stale comments in `admin/prove_lib/{lake,replay}.py` and `admin/lean_cache.py` from step 1's measurements (retaining the 14 GiB single-worker warning where appropriate).
   - Supersede `sh/memory-cap.sh`'s `32G/40G/8G` and `admin/memory-budget`'s `48 GiB / 16 CPUs` / 8-slot ceiling with limits grounded in step 1's measurements (and raise `host.py`'s `range(2, 9)` lock range so 128-core / 502 GiB hosts can use their actual headroom).
   - If introducing a lower scoped `--changed` cap, decide the tier *before* `sh/subshell.sh` / `cap_gate_scope` sets the cgroup `memory.max` (since `cap_gate_scope` only ever lowers limits), and handle `check_verdicts() == "rerun"` (`full_verdicts=True`) by re-launching the rerun in a fresh full-tier scope (or keeping full-tier caps whenever a delta rerun is possible) so an escalated rerun cannot OOM inside a scoped cap.
   - Preserve the `NO_CAP` / `SHARED_CAP` exclusive fallback and ensure older checkouts holding `lean.lock` remain safe.
   - Evaluate whether `sh/prove.sh` can avoid pinning a `quest gate` slot while sleeping on `--lean-slot` (or document the constraint if `quest-gate-*.scope` is required for `cap_gate_scope()`).
3. **Validate:**
   - Extend `admin/memory-budget-test` and `admin/prove-lib-test` for the updated worker/admission formulas, slot count > 8, and scoped-to-full rerun handling.
   - Verify with `admin/memory-budget-test`, `admin/prove-lib-test`, `sh/test-subshell.sh`, `just prove lean --changed`, and `just ci`.

## Hosts

- linux - measures cgroup v2 peak RSS and runs `admin/memory-budget-test` on Linux (`azure-x64` or `azure-arm`)

## Related

- [Proof checks run fast on pushes and dev, with strict full verification on release gates](/quest/m0/proof-speed/README.md) - overarching proof speedup epic
- [Fix admin/prove timeout signal race, Lake/VG lock gaps, and cold-deps slot admission](/quest/m0/proof-speed/harden-prove-signals-and-locks.md) - fixes `hold_lean_host` / cold `lean_deps` and `post_build_checks` concurrency bugs first
