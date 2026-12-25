# [M] Run build.yml's armv7 and Android ARM tests on real ARM CPUs

## Goal

`.github/workflows/build.yml`'s `armv7` tests, its armv7 `sh/abi-check.sh`, and its `armv7-linux-androideabi`, `aarch64-linux-android` and `arm-linux-androideabi` tests run on real ARM CPUs with no QEMU. An ordinary runner builds them. They execute on the Raspberry Pi 5 (`[self-hosted, public-aarch32]`) for upstream `main`, and on hosted `ubuntu-24.04-arm` elsewhere. A 32-bit leg on a CPU without AArch32 fails at once, naming the reason. A leg that cannot run natively becomes build-only.

Non-goals:

- The s390x, riscv64 and loongarch64 emulation, which [kixel-ai/rind#2889](https://github.com/kixel-ai/rind/pull/2889) removes.
- The instruction tracers `ct-qemu` (aarch64 and armv7), `sde64` and `ct-sde`. There the emulator is the measuring instrument, and [kixel-ai/rind#2878](https://github.com/kixel-ai/rind/issues/2878) exempts them.
- `fuzz.yml`'s `replay-armv7`. It already runs natively on hosted arm64, and uses `qemu-arm` only for a tier the drawn CPU cannot run. Without that fallback, one such draw among its per-target jobs would fail the weekly run, and `public-aarch32` does not admit `fuzz.yml`.
- `just armv7` on a developer's machine, which keeps its QEMU fallback.
- `bench.yml`'s armv7 rows ([armv7-bench-pi](/quest/m5/armv7-bench-pi.md)).

## Plan

Decided 2026-12-25 (maintainer, `/quest-import`):

- ✅ Run the Cortex-A15 tier (NEON without the crypto extension) natively on the Pi, hiding the extension in software with `RIND_CPU_DISABLE_{aes,pmull,sha1,sha2}` (rejected: keeping QEMU for the Cortex-A15 tier).
- ✅ Make a leg that cannot run natively build-only, even `arm-linux-androideabi`, CI's only full ARMv5TE test run (rejected: keeping QEMU for it).
- ✅ Run other refs, `stable` included, on hosted arm64, and fail where the CPU lacks AArch32 (rejected: a QEMU fallback).
- ✅ Leave s390x, riscv64 and loongarch64 to [kixel-ai/rind#2889](https://github.com/kixel-ai/rind/pull/2889), stacked on [kixel-ai/rind#2826](https://github.com/kixel-ai/rind/pull/2826). This quest owns the armv7 and Android half and closes the issue.

The design adapts the pruned `release-aarch32-pi` quest (`git show 5417fcab7^:quest/m4/release-aarch32-pi.md`).

**Runners**

- The Pi has one isolated slot (4 jobs, 8 GiB), so it only runs prebuilt binaries. Each leg gets a build job that uploads an artifact and a run job that downloads it.
- A run job takes `[self-hosted, public-aarch32]` only when `github.ref == 'refs/heads/main'`, `github.repository == 'kixel-ai/rind'` and `inputs.runner` is not `hosted`. Unlike the existing `runner` expressions, an explicit `async` must not send another ref there: the job would wait for a day. `stable`'s release checks therefore use hosted arm64 unless dotfiles widens access.
- Check AArch32 in a 32-bit run job's first step. The build is a separate job, so re-running the failed job (`gh run rerun --failed`) draws another machine without rebuilding. The error says so, since `stable`'s gate tolerates no failed job.
- Tests open vector files through the compile-time `env!("CARGO_MANIFEST_DIR")`, which names the build job's checkout. Read `CARGO_MANIFEST_DIR` at run time instead, in every test the legs run. nextest sets it to the remapped workspace; the Android runner must set it for each package, with the checkout visible in its sandbox.
- The legs queue behind each other and `bench.yml` for the slot. Record each leg's run time and queue wait, and size `timeout-minutes` from them.

**`armv7`**

- Build with `cargo nextest archive` and run with `cargo nextest run --archive-file ... --workspace-remap`, from a checkout of the same `ref`, which holds the vector files.
- Keep the build on aarch64 Linux (`public-async-arm64` on `main`), as now. The binaries link the flake's armhf glibc by absolute store path, and an x86_64 build would name a different path. The run job realizes that glibc from the cache, preferably through a small shell without the C toolchain or QEMU.
- Archive a second build with `--cfg rind_abi_check` for `sh/abi-check.sh`. Its `COMMAND` form skips the armv7 profile settings below, so move them ahead of it.
- Keep `CARGO_PROFILE_RELEASE_DEBUG_ASSERTIONS` and `CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS` on. A release build ignores `RIND_CPU_DISABLE_*` without debug assertions or `--cfg rind_cpu_disable`.
- In `sh/armv7-tiers.sh`, give `cortex_a15` a native prefix with the four denials where the CPU has the extension. `sh/armv7.sh` already sets `RIND_TEST_ARM_NEON=1 RIND_TEST_ARM_CRYPTO_EXT=0` on that tier, which fails the run if the denial does not take.
- Give CI a native-only mode in which any tier that would fall back to QEMU is an error, and unset `CARGO_TARGET_ARMV7_UNKNOWN_LINUX_GNUEABIHF_RUNNER` there.
- What this loses: an instruction from the extension that slipped into the NEON-only path faulted on QEMU's Cortex-A15, and no longer does on the Pi. Say so in the tier's docs.

**Android**

- Build the three ARM targets with `cross` on `ubuntu-latest`, as now. `x86_64-linux-android` and `i686-linux-android` already run natively and stay as they are.
- The NDK's `libc.so` is a link-time stub, so running needs a real system. Extract `/system` (its linker and libraries) from the images `Cross.toml` pins, and run each test binary with it bound at `/system`, such as under bubblewrap in a user namespace. The slot allows user namespaces but no fresh `/proc` mount, so bind the existing one. Hosted Ubuntu needs `.github/actions/userns` first.
- Pass each row's `RIND_TEST_ARM_*` expectations through. The aarch64 CPU test starts itself again as a child, so the sandbox must cover children too.
- Try each target on its own. If one cannot run natively, make that leg build-only (`cross build --tests`), and record why in `build.yml` and `docs/platforms.md`. Never keep QEMU for it.
- Drop `qemu-user-binfmt` from the job.

**Docs**: update the comments in `build.yml`, `sh/armv7.sh` and `sh/armv7-tiers.sh`, the QEMU claims in `docs/platforms.md`, `TESTING.md`'s armv7 tier rows if they still exist, and "Some GitHub arm64 runners lack AArch32" in `UPSTREAM.md`, where a re-run draws another machine.

**Verify**

- Before merging, run `just ci` and dispatch `build.yml` on the branch, which exercises the hosted route. Confirm each run job has no `qemu` process or binfmt handler, that the test counts match the QEMU jobs', that the binaries pass from a checkout at another path than the build's (hosted jobs share one, so this would otherwise first show on `pi`), and that native-only mode fails on a CPU without AArch32 (`public-async-arm64`'s has none).
- After merging, dispatch `build.yml` on `main` and confirm every run job lands on `pi`.

## Waiting

- kixel-ai/dotfiles: [`quest/m2/runner-pi-bringup.md`](https://github.com/kixel-ai/dotfiles/blob/main/quest/m2/runner-pi-bringup.md) step 1 completes, so `pi-kixel-ai-public-aarch32-1` is online. With an org admin's token, `gh api --paginate orgs/kixel-ai/actions/runners --jq '.runners[] | select(.name == "pi-kixel-ai-public-aarch32-1") | .status'` prints `online`.
- kixel-ai/dotfiles: [kixel-ai/dotfiles#1606](https://github.com/kixel-ai/dotfiles/issues/1606) admits `kixel-ai/rind/.github/workflows/build.yml@refs/heads/main` on `public-aarch32`. `gh issue view 1606 -R kixel-ai/dotfiles --json state --jq .state` prints `CLOSED`, and `public-aarch32.kixel-ai` in its `nixos/modules/ci-public-workflows.nix` lists the workflow.

## Closes

- [#2878](https://github.com/kixel-ai/rind/issues/2878)

## Related

- [kixel-ai/rind#2889](https://github.com/kixel-ai/rind/pull/2889) - removes the s390x and riscv64 emulated tests, the other half of the issue
- [kixel-ai/rind#2826](https://github.com/kixel-ai/rind/pull/2826) - removes the emulated constant-time checks, which `#2889` builds on
- [kixel-ai/rind#2789](https://github.com/kixel-ai/rind/pull/2789) - adds `build.yml`'s `tier` input and moves `android` to weekly; keep each leg's build and run jobs in the same tier
- [Gate stable with release-checks.yml](/quest/m0/release-gate.md) - calls `build.yml` from `stable`, where these legs run on hosted arm64
- [Run bench.yml's armv7 rows on the Pi](/quest/m5/armv7-bench-pi.md) - shares the Pi's one slot
