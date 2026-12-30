# [M] Gate merge queue on scoped Lean proofs (just prove lean --changed)

## Goal

Run scoped Lean verification (`just prove lean --changed`) in `.github/workflows/queue-build.yml` whenever a merge-queue candidate touches `rind/src/`, `proofs/`, `benchmarks/verified/`, `benchmarks/lean-proofs/`, or `admin/lean*` / `admin/prove*`—so broken Lean proofs, stale hand-model/upstream quotes, witness regressions, or widened trust bases are rejected before landing on `main` instead of tripping nightly `prove.yml` and marking `rind.kixel.me`'s `✓` entries stale.

Non-goals: running full uncached 2–4 hour `admin/prove lean` inside the 60-minute queue job (Sunday `weekly.yml` keeps full uncached replays, `nightly.yml` checks full `mode: push`, and toolchain/manifest bumps that refuse scoping route through the exit-2 full-replay handoff below), weakening `admin/lean-modules --changed` escalation rules, or delaying non-proof/non-Rust candidates (which fast-path out in seconds).

## Plan

Decided 2026-12-29 (maintainer, `/quest-plan` vision/agents audit): ✅ gate `queue-build.yml` on scoped Lean proofs (`just prove lean --changed`) once `slean` + caching make `--changed` fast (rejected: leaving proofs strictly post-merge in nightly where broken proofs land on `main` and mark `✓` stale).

Implementation steps:

1. **Measure post-`slean` scoped wall time and memory budget:**
   - Once [slean-hybrid-builds](/quest/m0/proof-speed/slean-hybrid-builds.md) lands, measure warm p50/p95 wall time and peak RSS of `just prove lean --changed` on representative single-family Rust and Lean diffs on `azure-x64`. Confirm warm scoped runs fit comfortably inside the queue's 60-minute budget without starving concurrent candidates.
2. **Add fast-path selection, exit-2 full-prove handoff, and `prove-changed` queue job (`.github/workflows/queue-build.yml`):**
   - Run `python3 admin/lean-modules --changed "$BASE"` before entering the `prove` dev shell or acquiring a Lean slot:
     - **Zero affected modules/checks:** fast-path skip the job in seconds.
     - **Scoped modules/checks (exit `0`):** run `just prove lean --changed` (backed by the runner's warm Lake/`slean` cache and `artifacts.kixel.quest` read-only cache sync) on a runner with sufficient RAM (`azure-x64` / `public-async` or the `public` queue runner, matching dotfiles' runner-group allowlist—note `queue-build.yml` runs from `main`, so document any required ruleset context update), failing loud on verdict drift, quote mismatch, or missing witness.
     - **Unscopable full-replay changes (exit `2`, e.g., `proofs/lean-toolchain` or non-Kraken `proofs/lake-manifest.json` bumps):** do not attempt a 2–4 hour full replay inside the 60-minute queue budget, and do not rely on a cold hosted 4-vCPU `ubuntu-24.04` `prove.yml -f all=true` dispatch (every `lean.d` marker hashes `lean --print-prefix` and its transitive `.olean` closure at `admin/kernel-replay-cache.py:30-31, 61-65`, and Lake artifacts are toolchain-scoped, so toolchain/Mathlib/Aeneas bumps miss `main`'s caches and exceed 360m on hosted runners). Instead (granting the job `actions: read` alongside `contents: read` and `id-token: write`), check via `gh api` for a passing full-replay `prove.yml` `lean` run on the PR's head whose `proofs/lean-toolchain` and `proofs/lake-manifest.json` match the candidate's, routed onto a runner that can finish a cold toolchain bump under 360m (either a writer-triggered `azure-x64` full-replay workflow that preserves `CONTRIBUTING.md:360`'s boundary against untrusted branch code on self-hosted runners, or a hosted `prove.yml -f all=true` run only after `slean` + pre-warmed toolchain artifacts prove `< 360m` completion). Pass when matching full-replay evidence exists; otherwise fail fast with an actionable instruction to run that full-replay route and re-queue once green.
3. **Validate with negative tests and update docs:**
   - Verify with negative dry-runs/tests that: (a) a candidate breaking a Lean proof, drifting a hand-model quote, or altering a theorem's blockers fails the scoped gate before merge; and (b) an exit-2 toolchain/manifest bump fails with the full-replay instruction when no matching passing full-replay run exists and passes when one matches the candidate's `proofs/lean-toolchain` and `proofs/lake-manifest.json`.
   - Update `CONTRIBUTING.md`, `proofs/README.md`, and `sh/test_affected.py` to reflect queue-gated scoped proofs and the exit-2 full-replay route, and verify with `just ci`.

## Hosts

- x86_64 - measures and validates `just prove lean --changed` on Linux x86_64 (`azure-x64`)

## Required

- [Pin slean and run hybrid slean builds with stock Lean replay](/quest/m0/proof-speed/slean-hybrid-builds.md) - brings warm scoped Lean elaboration times low enough to gate the merge queue without tail-latency stalls

## Related

- [Sync slean Lake cache through artifacts.kixel.quest and raise slean build concurrency](/quest/m0/proof-speed/slean-cache-and-concurrency.md) - further cuts cold/warm scoped wall times on queue runners
- [Bound hosted prove.yml workflow_dispatch Lean runs](/quest/m0/proof-speed/bound-prove-workflow-dispatch.md) - enables read-only `main` caches for matching-toolchain `-f all=true` dispatches (does not cover cold exit-2 toolchain/upstream bumps)
- [Share Lake builds with on-demand lake cache get/put](/quest/m0/proof-speed/lake-on-demand-cache.md) - replaces custom cache sync once Lean 4.38 lands
