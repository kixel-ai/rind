# [S] Gate prove.yml push runs to proof files or nightly and release

## Goal

Stop `.github/workflows/prove.yml` from booting hosted Lean and HOL Light runners on every ordinary `push` to `main` (which currently matches `rind/src/**`, `Cargo.toml`, `Cargo.lock`, `flake.nix`, and `flake.lock`), restricting `on.push` runs strictly to proof-file changes while leaving full proof verification over code/dependency edits to nightly/scheduled batches and release checks, without weakening `sh/release-proved.sh`'s release proof gate.

Non-goals: weakening release-gate proof soundness; changing what `admin/prove` checks in strict mode; duplicating `--fast` Lean driver / Lake caching ([prove-lean-time-limit](/quest/m0/nightly-green/prove-lean-time-limit.md)) or full unified nightly batching ([one-nightly](/quest/m0/nightly-green/one-nightly.md)).

## Plan

Verified state on `main`:

- `.github/workflows/prove.yml:41-93` triggers `on.push` on `main` for `rind/src/**`, `rind/Cargo.toml`, `rind/build.rs`, `Cargo.toml`, `Cargo.lock`, `.cargo/config.toml`, `flake.nix`, `flake.lock`, and ~45 other paths, causing hosted `ubuntu-24.04` runners (`bytes`, `keys`, `cosim`, `lean`) to boot on nearly every merged PR even when no proof changed.
- `sh/release-proved.sh:37-65` currently derives its release-proof pathspec by reading `.on.push.paths[]` from `.github/workflows/prove.yml` and checks for a passing `prove.yml` run on `main` (from `push`, `schedule`, or `workflow_dispatch`) covering the last commit that touched any of those paths.
- [one-nightly](/quest/m0/nightly-green/one-nightly.md) is blocked on `kixel-ai/quest` warm nightly batching, so `prove.yml` should stop wasting hosted minutes on ordinary pushes now rather than waiting for `one-nightly` and [release-gate](/quest/m0/release-checks/release-gate.md).

Implementation guidance:

- Extract the canonical full proof-input path list (currently `.on.push.paths[]`, including `rind/src/**`, `Cargo.lock`, `flake.lock`, `proofs/**`, `admin/*`, `thirdparty/s2n-bignum/**`, etc.) into a dedicated manifest or script input read by `sh/release-proved.sh`, so release gating still requires a passing `prove.yml` run on `main` (from nightly `schedule`, `workflow_dispatch`, or `push`) after ANY proof-relevant code, dependency, or toolchain change.
- Narrow `.github/workflows/prove.yml`'s `on.push.paths` strictly to proof-specific files (`proofs/**`, `admin/prove*`, `admin/hol-axioms*`, `admin/*-axioms.lean`, `admin/lean-modules`, `admin/kernel-replay.lean`, `thirdparty/s2n-bignum/**`, `.github/workflows/prove.yml`, `.github/actions/prove/**`) so proof PRs still get immediate `push` feedback on `main`, while ordinary `rind/src/**`, `Cargo.lock`, and `flake.lock` pushes wait for the nightly `schedule` run (or `workflow_dispatch` / release checks) instead of firing `prove.yml` on every merge.
- Update `prove.yml`'s header comments and `TESTING.md` to match, and verify `sh/release-proved.sh` still rejects a release commit whose `rind/src/**` edit has no passing nightly/dispatched `prove.yml` run on `main` while accepting one covered by a passing nightly or dispatched run.
- Record the before/after count of `prove.yml` push runs and hosted runner-minutes on `main`.

## Related

- [Add --fast Lean proof driver, deduplicate translations, and cache hosted Lake builds](/quest/m0/nightly-green/prove-lean-time-limit.md) - speeds up Lean runs when `prove.yml` does run ([#1595](https://github.com/kixel-ai/rind/issues/1595))
- [One batched nightly entry point runs rind's scheduled suites and refreshes main -> stable promotion](/quest/m0/nightly-green/one-nightly.md) - later folds `prove.yml` into the unified 6-hour batch
- [release-gate](/quest/m0/release-checks/release-gate.md) - later replaces `sh/release-proved.sh` with `release-checks.yml`
- [CI stops making PRs wait](/quest/m0/ci-speed/README.md) - overarching CI waste reduction epic
