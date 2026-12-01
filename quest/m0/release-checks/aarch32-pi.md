# [M] rind's armv6, armv7 and Android ARM release legs run natively on the Pi

## Goal

The release checks' armv6 and armv7 legs and Android's `arm-linux-androideabi`, `armv7-linux-androideabi` and `aarch64-linux-android` test binaries run natively on the Raspberry Pi 5 `public-aarch32` runner class, with no qemu binfmt handler involved, and each leg's time on the Pi is recorded against its qemu run. The scheduled batches keep running the same legs on GitHub's hosted runners under qemu, as kixel-ai/dotfiles' plan keeps public async work there.

Non-goals: the Pi itself, which kixel-ai/dotfiles provisions; big-endian targets ([s390x-ibm](/quest/m0/release-checks/s390x-ibm.md)).

## Plan

Decided 2026-12-01 by the maintainer (rind's release checks): ✅ armv6/armv7 legs and Android arm/armv7/aarch64 test binaries move to a Raspberry Pi 5 `public-aarch32` runner class (rejected, in kixel-ai/dotfiles' plan: renting an Ampere Altra VM outside the tailnet fleet; keeping qemu and making armv7 signal only). The Pi's Cortex-A76 executes AArch32 at EL0, which GitHub's arm64 runners' Neoverse cores and Apple silicon don't.

Legs, with medians over 2026-11-24 to 2026-12-01 on GitHub's runners ([speed](/quest/m0/release-checks/speed.md) has the full table):

- `build.yml`'s `armv7` (27 min on `ubuntu-24.04-arm`, its CPU-tier runs partly under qemu), `qemu (armv6)` (31) and `qemu (armv6-softfloat)` (26).
- `build.yml`'s `android (arm-linux-androideabi)` (45 to 57), `android (armv7-linux-androideabi)` (37 to 41) and `android (aarch64-linux-android)` (20 to 24), which run `cross test` with qemu-user's binfmt handlers. On the Pi, build them for the target and run the test binaries against the NDK's loader directly.
- `python.yml`'s armv7 wheel test, run under qemu-user today.

The `public-aarch32` group admits workflows at `refs/heads/main`, while a release pick runs on a `quest-queue/main/` ref, so these legs live in suites `release-checks.yml` calls at `@main` ([release-gate](/quest/m0/release-checks/release-gate.md)), and the group must admit those suites' workflow paths; give dotfiles the list. Each leg takes its runner from an input, so `release-checks.yml` passes `[self-hosted, public-aarch32]` and the batches pass the hosted runner they use today. Keep the armv6 legs' CPU model in mind: qemu runs them on an ARM1176, and the Pi's core runs armv6 code natively but has NEON and more, so check that the armv6 shells' tests still deny what an ARM1176 lacks (`RIND_CPU_DISABLE_*`, as `sh/armv7.sh`'s tiers do) and say so in the PR.

Outside this quest's scope, noted so nothing waits on it by mistake: kixel-ai/dotfiles' `pi.md` also lists `bench`'s `native (armv7-unknown-linux-gnueabihf)` rows and `coverage`'s armv7 `measure` row, which are signal, while its runner group admits only release-check workflows at `refs/heads/main`. They stay on hosted runners unless dotfiles widens the group.

Verify: a real release candidate in the queue (or, before one comes, a dispatched `release-checks.yml` run on `main`, followed by the first real candidate) runs each leg on the Pi with no `qemu-arm` process (check with `ps` in the job, or by unregistering binfmt in the container), and the PR records each leg's Pi time beside its qemu median.

## Waiting

- kixel-ai/dotfiles: [#511](https://github.com/kixel-ai/dotfiles/pull/511) lands and `quest/m0/runner-classes/pi.md` is done, so a `public-aarch32` runner is registered in kixel-ai; check that `pi.md` is deleted from dotfiles' `main` and that `gh api orgs/kixel-ai/actions/runners --jq '.runners[] | select(.labels[].name == "public-aarch32") | .status'` prints `online`.
- Maintainer: ctgrind's `armv7-qemu` row is on your 2026-12-01 list of legs moving to the Pi, but it runs qemu as its measuring instrument, not to emulate a missing CPU. `admin/ct-qemu` traces armv7's crypto-extension code under qemu-arm's `max` CPU through a TCG plugin, because Valgrind hides that extension; the armhf Valgrind rows already run natively on arm64 runners. On the Pi it would still run under qemu, on slower cores. It is also weekly signal, and dotfiles' `public-aarch32` group admits only release-check workflows. Where should it run?
  - Keep it on GitHub's hosted runner (Recommended) - same check, same instrument, free hosted minutes, no runner-group exception
  - Move it to the Pi anyway - dotfiles' group must also admit `ctgrind.yml`, and the run is slower than on hosted x86_64

## Required

- [release-gate](/quest/m0/release-checks/release-gate.md) - creates `release-checks.yml`
