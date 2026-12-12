# [M] Run weekly bench.yml on azure-ci and azure-arm

## Goal

`.github/workflows/bench.yml`'s `main` runs on `kixel-ai/rind` run on `azure-ci` (`[self-hosted, public-async]`) for `instructions` and all nine `x86_64-unknown-linux-gnu` `native` matrix rows, and on `azure-arm` (`[self-hosted, public-async-arm64]`) for the three `aarch64-unknown-linux-gnu` `native` matrix rows, while keeping `armv7-unknown-linux-gnueabihf` (two rows), `gate`, and all branch, fork, and non-`main` bisect dispatches on GitHub's hosted runners. Before-and-after runs confirm clean NixOS execution (without `apt-get`, `dtolnay/rust-toolchain`, or compiling `cargo-swole`), repeatable ratios under `async.slice` load so `gate` does not false-fail, no merge-queue latency regression on `public` or `public-linux-arm64`, and updated `benchmarks/gaps.toml`, `TESTING.md`, and workflow comments for the fixed Xeon 6973P-C and Cobalt 200 CPUs.

Non-goals: moving `armv7-unknown-linux-gnueabihf` rows off hosted `ubuntu-24.04-arm` (Cobalt 200 lacks AArch32, so `setarch linux32` fails); moving `timing.yml` or `ctgrind.yml`; adding `azure-ci` and `azure-arm` to `admin/bench-report` (owned by [azure-report-hosts](/quest/m5/bench/azure-report-hosts.md)).

## Plan

Decided 2026-12-12 (maintainer): ✅ revisit the earlier 2026-12-12 `public-async` non-goal for `bench.yml` and run `bench.yml`'s x86_64 and aarch64 `main` jobs on `azure-ci` and `azure-arm` (rejected: keeping `bench.yml` on GitHub-hosted runners).

- Add a Nix dev shell in `flake.nix` for `native` timing rows (e.g., `bench-native`, providing pinned `rust-stable.minimal`, `packages.swole`, `jq`, `python3`, `cmake`, `pkg-config`, and `openssl`) without `devShells.bench`'s `VALGRIND_BUG_494162=1` env var and x86-only `adx` `shellHook` (which fails on `aarch64-linux` and would distort `no-adx` x86_64 rows). Keep `devShells.bench` unchanged for `instructions` (`swole sim`).
- Apply the upstream-`main` allowlist guard so branch, fork, and non-`main` bisect dispatches stay on hosted runners instead of sitting queued for 24 hours:
  - `instructions` and `x86_64-unknown-linux-gnu` `native` rows: `github.ref == 'refs/heads/main' && github.repository == 'kixel-ai/rind' && fromJSON('["self-hosted","public-async"]') || 'ubuntu-24.04'`
  - `aarch64-unknown-linux-gnu` `native` rows: `github.ref == 'refs/heads/main' && github.repository == 'kixel-ai/rind' && fromJSON('["self-hosted","public-async-arm64"]') || 'ubuntu-24.04-arm'`
  - `armv7-unknown-linux-gnueabihf` `native` rows stay on `'ubuntu-24.04-arm'`, and `gate` stays on `'ubuntu-24.04'`.
- In `native`, guard `dtolnay/rust-toolchain`, `Install swole`, and `Install OpenSSL` (`apt-get`) with `runner.environment != 'self-hosted'`, and on self-hosted NixOS runners invoke `Select benchmarks`, `Run benchmarks`, and `Save results` inside `nix develop .#bench-native --command ...` (reusing Nix-cached `packages.swole`).
- Before merging, verify the branch fallback by dispatching a scoped `bench.yml` (`-f benches='sha2'`) on the PR branch and confirming every job runs on hosted Ubuntu runners.
- After merging to `main`, dispatch `bench.yml` twice on `main` (and observe a scheduled run) to check:
  - Ratio repeatability under normal `azure-ci` and `azure-arm` CI/agent load (`async.slice` `CPUWeight=20`), confirming `gate` passes cleanly across consecutive runs.
  - `public` and `public-linux-arm64` merge-queue latency during concurrent `bench.yml` runs.
  - Any `benchmarks/gaps.toml` tier entries that close or open once x86_64 runs consistently on Intel Xeon 6973P-C (such as the AMD EPYC-only `aes*-kw-unwrap` gap) and aarch64 runs consistently on Cobalt 200.
- Size `timeout-minutes` on switched jobs from measured durations, and update `bench.yml` comments and `TESTING.md`.

## Required

- [public-async-canary](/quest/m0/nightly-green/public-async-canary.md) - validates `.github/actions/nix`'s self-hosted guard and `public-async` routing on `azure-ci` first

## Waiting

- kixel-ai/dotfiles: `azure-ci` is resized ([kixel-ai/dotfiles#1019](https://github.com/kixel-ai/dotfiles/pull/1019)), `azure-arm` is provisioned (`quest/m0/azure-offload/azure-arm-host.md`), and [kixel-ai/dotfiles#1024](https://github.com/kixel-ai/dotfiles/issues/1024) lands and deploys `bench.yml@refs/heads/main` admission for `public-async` on `azure-ci` and `public-async-arm64` on `azure-arm`; check that `gh issue view 1024 -R kixel-ai/dotfiles --json state --jq .state` prints `CLOSED` and `gh api orgs/kixel-ai/actions/runners --jq '[.runners[] | select(.status == "online") | select(.name | test("^azure-(ci-kixel-ai-public-async|arm-kixel-ai-public-async-arm64)"))] | length'` is at least `2`.

## Related

- [azure-report-hosts](/quest/m5/bench/azure-report-hosts.md) - adds `azure-ci` and `azure-arm` to `admin/bench-report`
- [public-async-remaining](/quest/m0/nightly-green/public-async-remaining.md) - switches the other Nix-backed async x86_64 workflows onto `public-async`
