# [S] Finish dropping emulated s390x, riscv64, and loongarch64 CI targets and orphaned sh/qemu.sh

## Goal

Complete the `s390x`, `riscv64`, and `loongarch64` emulation removal half of [#2878](https://github.com/kixel-ai/rind/issues/2878): delete the orphaned `sh/qemu.sh` script, `justfile`'s `qemu` recipe, any unused QEMU cross-emulation dev shells and `ctgrind.yml` QEMU legs for `s390x`/`riscv64`/`loongarch64`, and update `docs/platforms.md` and `docs/audit/overview.md` to reflect that CI no longer runs emulated `s390x`/`riscv64`/`loongarch64` runtime tests (while `miri (s390x)` remains in `weekly.yml`).

Non-goals: restoring `coverage.yml`, Kani harnesses, `spec-fuzz`, or scheduled `timing.yml` deleted by [#2818](https://github.com/kixel-ai/rind/pull/2818); removing native ARMv7/Android work owned by [native-armv7-and-android-arm](/quest/m0/ci-diet/native-armv7-and-android-arm.md); or removing `ct-qemu` / `ct-sde` instruction tracers exempted by [#2878](https://github.com/kixel-ai/rind/issues/2878).

## Plan

Decided 2026-12-27 (maintainer, `/quest-plan` PR audit): ✅ accept [#2818](https://github.com/kixel-ai/rind/pull/2818)'s deletions (relying on Lean panic-freedom, weekly fuzzers, and `spec-tests`) and finish [#2878](https://github.com/kixel-ai/rind/issues/2878) cleanly by deleting orphaned `sh/qemu.sh` and documenting the `s390x`/`riscv64` drop (rejected: restoring Kani/`spec-fuzz`; restoring `build / qemu (s390x)` in `weekly.yml`).

Context: [#2889](https://github.com/kixel-ai/rind/pull/2889) was closed without merging, and [#3001](https://github.com/kixel-ai/rind/pull/3001) subsequently dropped `build / qemu` from `.github/workflows/build.yml` without deleting `sh/qemu.sh` or cleaning up its references, leaving `sh/qemu.sh` and `justfile:49` orphaned from CI and the docs out of sync. (`quest/m4/release-s390x-ibm.md` was already deleted as superseded by `#2878`.)

Implementation steps:
1. Delete `sh/qemu.sh` and remove the `qemu` recipe in `justfile:49` plus any stale references in `sh/crates.sh:5`, `sh/tasks/cross.sh:10`, and `quest/m4/extract-rind-low.md:31`.
2. Audit `.github/workflows/ctgrind.yml`, `.github/workflows/build.yml`, and `flake.nix` for any remaining emulated `qemu-s390x`, `qemu-riscv64`, `qemu-loongarch64`, `ctgrind-{s390x,riscv64}`, or `ct-qemu-loongarch64` legs/shells not needed by compile-only `cross` checks or `ct-qemu` (aarch64/armv7/i686) tracers, and delete them.
3. Audit `docs/platforms.md`, `docs/audit/overview.md`, and `CONTRIBUTING.md` and update only claims that are actually stale (`docs/platforms.md:137-142` already describes runtime coverage accurately; where `riscv64gc` or `loongarch64` CI checks are mentioned, state accurately that they are built and scanned only by `admin/ct-vartime:139-144`, not `sh/tasks/cross.sh`, and that `s390x` runtime coverage is weekly `miri (s390x)`).
4. Verify with `just ci` (`nix`, `shell`, `gh`, `audit`, `cross`).

## Related

- [Run build.yml's armv7 and Android ARM tests on real ARM CPUs](/quest/m0/ci-diet/native-armv7-and-android-arm.md) - owns the ARMv7/Android half and closes [#2878](https://github.com/kixel-ai/rind/issues/2878)
