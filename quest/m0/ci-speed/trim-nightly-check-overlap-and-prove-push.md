# [S] Cut prove.yml push VM churn and deduplicate nightly check against build and lints

## Goal

Eliminate recurring push and nightly CI compute waste (**~90+ wasted `prove.yml` VMs/wk** plus duplicate nightly `wasm` and `cross` runs in `check.yml`) with **zero reduction in nightly Promotion PR, weekly, or pre-release coverage**:

1. **Deduplicate nightly `check.yml` against `build.yml` and `lints.yml`:** Every night in `nightly.yml`, `check.yml` runs `quest test --tier nightly --all` including `wasm` and `cross` (`aarch64` + `portable` + `wasm32`), while `build.yml` runs `wasm`, `portable`, and `build (ubuntu-24.04-arm)` and `lints.yml` runs `clippy-aarch64` on the exact same `headSha`. Skip strictly redundant tasks when `check.yml` is invoked by `nightly.yml` (via a `workflow_call` input), preserving every unique check (such as `armv7` clippy and `wasm-fixture`) and keeping all tasks enabled on `workflow_dispatch` and `release-checks.yml`.
2. **Eliminate ~90+ wasted `prove.yml` `push` trigger VMs/wk before `release-gate` cutover:** Today `.github/workflows/prove.yml:59-160` fires on almost every push to `main` just to boot an Ubuntu VM in `select`, query GitHub's REST API per commit to check whether it came from a `release-plz-` PR, and skip every job. Until [release-gate](/quest/m0/release-gate.md) deletes `prove.yml`'s `push` trigger entirely, stop ordinary non-release PR merges from booting `select` VMs (while preserving `sh/release-proved.sh`, `admin/replay_status.py`, and release-PR proof runs).

Non-goals: dropping `build.yml`'s `arm32` matrix from the nightly Promotion PR gate (keep `arm32` nightly until [release-gate](/quest/m0/release-gate.md) runs `tier: full` on promotions or the maintainer approves moving it to weekly), editing `kixel-ai/dotfiles` runner slice weights (file cross-repo if nightly `prove / lean` still contends with `async.slice` `CPUWeight=20` after `#3294`/`#3305`), or duplicating [release-gate](/quest/m0/release-gate.md).

## Plan

Decided 2027-01-01 (Orchestrator, `/quest-plan` CPU dev-cycle audit): ✅ deduplicate nightly `check.yml` against `build.yml`/`lints.yml` and stop non-release `prove.yml` push VM churn while keeping `build.yml`'s `arm32` nightly promotion coverage intact (rejected: dropping `arm32` from the nightly Promotion PR gate without a maintainer decision; waiting on externally-blocked `release-gate` to stop ~90 wasted `prove.yml` push runs/wk).

Implementation steps:
1. **Deduplicate `check.yml` in `nightly.yml`:**
   - Audit exact task-by-task overlap between `check.yml`'s `wasm` + `cross` tasks (`sh/tasks/wasm.sh`, `sh/tasks/cross.sh`) and `nightly.yml`'s `build.yml` (`wasm`, `portable`, `build (ubuntu-24.04-arm)`) + `lints.yml` (`clippy-aarch64`).
   - Add a `workflow_call` input to `check.yml` (passed only by `nightly.yml`, never on `workflow_dispatch` or `release-checks.yml`) to skip strictly redundant tasks, ensuring no unique check (such as `armv7` clippy or `wasm-fixture`) is dropped.
2. **Cut non-release `prove.yml` `push` VMs:**
   - Inspect `sh/release-proved.sh` and `admin/replay_status.py` to see what `prove.yml` events they accept for a release commit on `main`.
   - Replace or narrow `prove.yml`'s `push` trigger so ordinary non-release PR merges stop booting `select` VMs (~90+/wk), while release-PR merges and `sh/release-proved.sh` continue working identically (update `sh/test-release-attestation.sh`, `sh/test_nightly.py`, and `sh/test_affected.py` as needed).
3. **Verify:**
   - Run `just ci` (`gh`, `shell`, `quest`), verify `actionlint`, `sh/test_nightly.py`, and `sh/test_affected.py` pass cleanly.

## Related

- [Gate stable with release-checks.yml and publish from it daily](/quest/m0/release-gate.md) - eventually retires `prove.yml`'s `push` trigger and runs `tier: full` on promotions
- [Fix prove-bytes merge-queue HOL Light rebuilds and scope PR triggers](/quest/m0/ci-speed/fix-prove-bytes-queue-cache-and-scope.md) - companion CI/queue compute reduction
