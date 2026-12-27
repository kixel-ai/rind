# [S] Run build.yml's aarch64-linux-android tests natively without QEMU

## Goal

`.github/workflows/build.yml`'s `aarch64-linux-android` leg runs natively on `ubuntu-24.04-arm` (using extracted `/system` libraries from the `Cross.toml` image inside a user namespace without QEMU), dropping `qemu-user-binfmt` from `build.yml`'s `android` job while keeping full AArch64 Android runtime coverage (`RIND_TEST_ARM_CRYPTO_EXT=1`).

Non-goals: running 32-bit ARM (`armv7`, `armv7-linux-androideabi`, `arm-linux-androideabi`) runtime tests or using the Raspberry Pi runner (all 32-bit ARM targets become build-only in [drop-armv7-asm-and-proofs](/quest/m0/scope-diet/drop-armv7-asm-and-proofs.md)); removing `ct-qemu` instruction tracers exempted by [#2878](https://github.com/kixel-ai/rind/issues/2878).

## Plan

Decided 2026-12-27 (maintainer, `/quest-plan` first-principles audit + PR #3033 review): ✅ keep 64-bit `aarch64-linux-android` runtime testing in `build.yml` while moving 32-bit ARM targets to build-only, eliminating QEMU from `build.yml` without needing the `kixel-ai/dotfiles` Raspberry Pi 5 runner (rejected: making `aarch64-linux-android` build-only alongside 32-bit ARM; waiting on the Pi runner for 32-bit ARM).

Implementation steps:

1. **Build and run `aarch64-linux-android` natively on `ubuntu-24.04-arm`:**
   - Build `aarch64-linux-android` tests with `cross build --tests` on `ubuntu-latest` (or natively on `ubuntu-24.04-arm`) and extract `/system` (linker and shared libraries) from the `Cross.toml` Android image.
   - Run the test binaries natively on `ubuntu-24.04-arm` under bubblewrap in a user namespace (`.github/actions/userns`) with `/system` bound, passing `RIND_TEST_ARM_CRYPTO_EXT=1` and remapping `CARGO_MANIFEST_DIR` at runtime so vector tests find `thirdparty/`.
   - Remove `qemu-user-binfmt` from `build.yml`'s `android` job (once [drop-armv7-asm-and-proofs](/quest/m0/scope-diet/drop-armv7-asm-and-proofs.md) makes `armv7-linux-androideabi` and `arm-linux-androideabi` build-only).
2. **Verify:**
   - Dispatch `build.yml` on the branch and confirm `aarch64-linux-android` runs natively with no `qemu` process or binfmt handler and matching test counts, then update `docs/platforms.md` and `build.yml` comments.

## Required

- [Drop armv7 assembly, AArch32 HOL Light proofs, and 32-bit ARM runtime CI](/quest/m0/scope-diet/drop-armv7-asm-and-proofs.md) - moves 32-bit ARM (`armv7`, `armv7-linux-androideabi`, `arm-linux-androideabi`) to build-only so `qemu-user-binfmt` can leave `build.yml`'s `android` job

## Closes

- [#2878](https://github.com/kixel-ai/rind/issues/2878)

## Related

- [Finish dropping emulated s390x, riscv64, and loongarch64 CI targets and orphaned sh/qemu.sh](/quest/m0/ci-diet/drop-orphaned-qemu-emulation.md) - removes the remaining non-ARM QEMU scripts
