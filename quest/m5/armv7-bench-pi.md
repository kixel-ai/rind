# [XS] Run bench.yml's armv7 rows on the Raspberry Pi

## Goal

On upstream `main`, `.github/workflows/bench.yml`'s two `armv7-unknown-linux-gnueabihf` `native` rows (native and `no-crypto`) run on the Raspberry Pi 5 (`[self-hosted, public-aarch32]`) instead of hosted runners, some of which lack AArch32. Branch, fork and other dispatches stay on `ubuntu-24.04-arm`, and a CPU without AArch32 still fails at "Record the CPU".

Non-goals: the x86_64 and aarch64 rows ([azure-bench-workflow](/quest/m5/azure-bench-workflow.md)), and `build.yml`'s tests ([native-armv7-and-android-arm](/quest/m0/ci-diet/native-armv7-and-android-arm.md)).

## Plan

Decided 2026-12-25 (maintainer, `/quest-import`): ✅ restore this routing once the Pi runner is online (rejected: leaving the armv7 rows unowned after [kixel-ai/rind#2828](https://github.com/kixel-ai/rind/pull/2828) pruned their quest). The design adapts that quest (`git show 5417fcab7^:quest/m5/bench/armv7-bench-pi.md`).

- Route both rows with `github.ref == 'refs/heads/main' && github.repository == 'kixel-ai/rind' && fromJSON('["self-hosted","public-aarch32"]') || 'ubuntu-24.04-arm'`.
- The Pi's slot has Nix but no `apt-get` or rustup. Guard the toolchain, "Install swole" and armhf `apt-get` steps with `runner.environment != 'self-hosted'`, and run the row's other steps there in a Nix shell holding Rust with the armv7 target, `packages.swole`, `gh` (the scheduled run downloads the previous results), `jq`, `util-linux`, `python3`, and the armhf C toolchain and OpenSSL. Extend [azure-bench-workflow](/quest/m5/azure-bench-workflow.md)'s `bench-native` shell if it has landed.
- Point the armhf compiler and OpenSSL variables, which name Ubuntu's paths, at that shell's on the Pi, and leave `CARGO_TARGET_ARMV7_UNKNOWN_LINUX_GNUEABIHF_RUNNER` unset, since these rows time native code.
- The slot has 4 jobs and 8 GiB, so size `timeout-minutes` from the first runs.
- Say in `bench.yml`'s comments, `admin/bench-report`'s prose, `CONTRIBUTING.md` and `UPSTREAM.md` ("Some GitHub arm64 runners lack AArch32") that scheduled armv7 times come from the Pi's Cortex-A76, a new baseline rather than a continuation of the hosted Neoverse times.
- Verify: before merging, run `just ci` and dispatch `bench.yml` with `-f benches='aes_gcm'` on the branch, confirming the rows stay hosted. After merging, dispatch it on `main` and confirm both rows complete on `pi`, then check the first scheduled run, which alone compares with previous results. Give their durations and queue waits to kixel-ai/dotfiles' bring-up quest, which waits on this routing.

## Waiting

- kixel-ai/dotfiles: [`quest/m2/runner-pi-bringup.md`](https://github.com/kixel-ai/dotfiles/blob/main/quest/m2/runner-pi-bringup.md) step 1 completes, so `pi-kixel-ai-public-aarch32-1` is online (`public-aarch32` already admits `bench.yml@refs/heads/main`). With an org admin's token, `gh api --paginate orgs/kixel-ai/actions/runners --jq '.runners[] | select(.name == "pi-kixel-ai-public-aarch32-1") | .status'` prints `online`.

## Related

- [Run build.yml's armv7 and Android ARM tests on real ARM CPUs](/quest/m0/ci-diet/native-armv7-and-android-arm.md) - shares the Pi's one slot
- [Run weekly bench.yml on azure-ci and azure-arm](/quest/m5/azure-bench-workflow.md) - moves the other rows and adds the `bench-native` shell
