# [S] Trim the 10-arch QEMU matrix to three representative targets

## Goal

`.github/workflows/build.yml`'s `qemu` matrix runs three representative portable-backend targets (`s390x` for 64-bit big-endian, `powerpc` for 32-bit big-endian, and `riscv64` for 64-bit little-endian; 32-bit little-endian stays covered by `armv7` and `i686-windows`), removing the seven redundant QEMU legs (`riscv64-musl`, `loongarch64`, `armv6`, `armv6-softfloat`, `powerpc64le`, `powerpc64`, `i686`) and their unused Nix cross-toolchain devShells.

Non-goals: dropping `armv7`, `i686-windows`, `wasm`, `android`, `ios`, `musl`, or ESP32-S3, or dropping portable-backend portability guarantees for other architectures.

## Plan

Decided 2026-12-11 (maintainer, `/quest-plan`): ✅ trim `build.yml`'s 10-target QEMU matrix to 3 representative targets (`s390x`, `powerpc`, `riscv64`) while keeping `armv7` custom assembly (with `armv7` proofs parked in `m5`) and ESP32-S3 (rejected: keeping all 10 redundant QEMU targets; dropping `armv7` assembly or ESP32-S3).

Steps:

- Narrow `.github/workflows/build.yml`'s `qemu.strategy.matrix.shell` from `[s390x, riscv64, riscv64-musl, loongarch64, armv6, armv6-softfloat, powerpc64le, powerpc64, powerpc, i686]` to `[s390x, powerpc, riscv64]`.
- Remove the seven unused cross-toolchain devShells (`riscv64-musl`, `loongarch64`, `armv6`, `armv6-softfloat`, `powerpc64le`, `powerpc64`, `i686`) from `flake.nix` and any references in `sh/qemu.sh`, `sh/dispatch.sh`, `justfile`, `PLATFORMS.md`, `TESTING.md`, and `admin/ct-vartime` (only where those removed shells are invoked, keeping `i686-windows` and `i686-linux-android` intact).
- Update `quest/m2/confidence/ct-portable-targets.md` (if still open) to match the retained portable targets (`s390x`, `powerpc`, `riscv64`, plus `i686` only if tested separately).
- Verify with `just ci` and `quest check`.
