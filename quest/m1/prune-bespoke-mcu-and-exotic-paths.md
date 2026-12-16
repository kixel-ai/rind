# [M] Prune bespoke MCU and museum-arch code paths in favor of portable

## Goal

Keep every target building cleanly and running in constant time on `rind`'s `portable` backend, while deleting low-leverage bespoke MCU and museum-arch assembly, scanners, and Nix/CI special-cases that bloat maintenance, audit scope, and `UPSTREAM.md`: ESP32-S3 Xtensa IRAM SHA-256 assembly and its layout scanner (`rind/src/low/portable/sha256_iram.rs`, `rind_sha256_iram`, `admin/esp32s3-sha256-layout*`, dropping the SHA-256 layout step from `.github/workflows/esp32s3-sha256-layout.yml` while keeping and renaming the workflow for the retained weekly `esp32s3-poly1305` scan), 32-bit big-endian PowerPC custom Valgrind/BFD/CT-suppression hacks (`admin/ctgrind-powerpc.supp`, `powerpc`/`ctgrind-powerpc` Nix shells and `pkgsCross.ppc32` workarounds), and unproven pre-SSSE3 x86_64 bespoke paths—while **retaining** live constant-time portable protections (`mul16`, `rind_poly1305_split` + `admin/esp32s3-poly1305` + `rind/src/lib.rs:27`'s Xtensa `asm_experimental_arch` gate needed by `hide.rs` and `vartime_planted.rs`), live `proofs/Rind/Mcu/Sha512Rolled.lean` (and the `Mcu` translation switched to the proven portable SHA-256 compression proof), and proven SSE2 AES (`benchmarks/verified.toml:961,969`)—and fix the layering leak where `rind/src/high/signature/rsa.rs:655` gates on `target_arch = "x86_64"` outside `low`.

Non-goals: removing live constant-time protections (`rind/src/low/generic/mul16.rs`, `rind_mul16*`, `rind_poly1305_split`, or `admin/esp32s3-poly1305` while the Xtensa compiler branches on 64-bit addition carries per `UPSTREAM.md:89-93`), deleting `proofs/Rind/Mcu/Sha512Rolled.lean` or the `Mcu` Aeneas translation used by [aes-portable](/quest/m3/verified/aes-portable.md) and [rsa-portable-limb32](/quest/m3/verified/rsa-portable-limb32.md), replacing proven SSE2 AES with unproven portable 64-bit AES (`rind/src/low/generic/aes_nohw.rs:15-17`), breaking `no_std + alloc` / `portable` builds (`s390x` covers big-endian; `i686`/`armv7` cover 32-bit), or dropping `armv7` / `x86_64` / `aarch64` backends.

## Plan

Decided 2026-12-14 (maintainer, `/quest-plan`): ✅ keep all targets building in constant time via `portable` while pruning bespoke ESP32-S3 IRAM SHA-256 assembly/layout tooling (a target-specific exception to `AGENTS.md`’s >10% protection), 32-bit PowerPC custom CI/suppression hacks, and unproven pre-SSSE3 x86_64 bespoke paths—explicitly keeping live `mul16`, `rind_poly1305_split` + `admin/esp32s3-poly1305`, `proofs/Rind/Mcu/Sha512Rolled.lean`, and proven SSE2 AES (rejected: deleting live CT protections or existing proofs; keeping ESP32-S3 IRAM SHA-256 and 32-bit PowerPC custom Nix/Valgrind hacks).

On the Seeed XIAO ESP32-S3, IRAM SHA-256 took 65–74% of the flash-based HACL* time for 1,200 B to 16 KB (`rind/src/low/portable/sha.rs`). The planned switch therefore costs about 35–54% more time there. This exception covers only that implementation and preserves the SHA-256 proof.

- **Remove ESP32-S3 bespoke IRAM SHA-256 stack (keeping `rind_poly1305_split`, `admin/esp32s3-poly1305`, and its weekly workflow):**
  - Delete `rind/src/low/portable/sha256_iram.rs`, `rind_sha256_iram` in `rind/build.rs`, and `admin/esp32s3-sha256-layout` + `admin/esp32s3-sha256-layout.py` (updating [extract-rind-low](/quest/m0/dev-speed/extract-rind-low.md) to drop `rind_sha256_iram`).
  - Keep `rind/src/lib.rs:27`'s `#![cfg_attr(target_arch = "xtensa", feature(asm_experimental_arch))]` (required by `rind/src/low/generic/hide.rs:24` for Poly1305 mask selection and `rind/src/low/vartime_planted.rs` for `admin/esp32s3-poly1305`), and keep the weekly ESP32 workflow (`.github/workflows/esp32s3-sha256-layout.yml`, renamed e.g. to `esp32s3-poly1305.yml` with only the `esp32s3-poly1305` step, updating `quest.toml:375-376`, `sh/dispatch.sh:597-602`, and `one-nightly.md:25` references) so weekly `main` scanning of `esp32s3-poly1305` is preserved.
  - Keep `rind_poly1305_split`, `admin/esp32s3-poly1305`, the `esp32s3` Nix shell, `rind/src/low/generic/mul16.rs`, `rind_mul16*`, and `proofs/Rind/Mcu/` (`Sha512Rolled.lean` and the 32-bit portable `Mcu` Aeneas translation). Update the `Mcu` translation and proofs to match the deletion of `sha256_iram.rs`: drop `--cfg rind_sha256_iram` at `admin/prove:5016`, remove the `sha256_iram.rs` quote check at `admin/prove:2967`, retire `Sha256IramModel.lean`, and switch `proofs/Rind/Mcu/ShaBlocks.lean:41` to the existing proven portable SHA-256 compression theorem (`generic_sha256_compress_blocks_spec` in `proofs/Rind/Portable/Sha256Compress.lean:430`) so strict Lean verification remains green with zero proof loss.
- **Retire 32-bit PowerPC bespoke CT/Nix hacks:**
  - Delete `admin/ctgrind-powerpc.supp` (which suppressed all `curve25519-dalek` branches anyway), the `powerpc` / `ctgrind-powerpc` Nix shells and `pkgsCross.ppc32` BFD workarounds in `flake.nix`, and their entries in `ctgrind.yml`, `build.yml`, and `UPSTREAM.md` (`s390x` already covers big-endian).
  - Remove the retired `powerpc` QEMU signal row from [release-checks-speed](/quest/m1/release-checks-speed.md). Verify the emulated worker default in `admin/ctgrind` on a retained shell (`ctgrind-riscv64` or `ctgrind-s390x`).
- **Drop unproven pre-SSSE3 x86_64 bespoke paths (preserving proven SSE2 AES):**
  - Keep proven SSE2 AES (`benchmarks/verified.toml:961,969`) untouched until [aes-portable](/quest/m3/verified/aes-portable.md) proves a replacement.
  - Audit and retire any remaining *unproven* pre-SSSE3 x86_64-only bespoke ports (such as unproven scalar/SSE2-only wrappers where `low::generic` already provides a constant-time portable implementation) without regressing any `benchmarks/verified.toml` ✓.
  - Audited: aws-lc's integer SHA-1 stays for x86_64 CPUs without SSSE3, since portable SHA-1 is about 1.25x slower there, beyond the 10% `AGENTS.md` protects. Nothing else unproven remained.
- **Fix `high/` layering breach:**
  - Replace the `target_arch = "x86_64"` const-assert in `rind/src/high/signature/rsa.rs:655` with a `rind_backend` or `low`-provided constant so `admin/structure` can forbid `target_arch` outside `low/` (`docs/architecture.md:122`).
- **Update docs:**
  - Update `docs/platforms.md`, `ALGORITHMS.md`, `TESTING.md`, `UPSTREAM.md`, and `CONTRIBUTING.md`.
- **Validation:** run `just ci`, `just portable`, `just wasm`, and `admin/prove lean`; confirm zero `benchmarks/verified.toml` regressions and zero constant-time regressions; report removed LOC, removed Nix shells, and removed `UPSTREAM.md` entries.

## Waiting

- Maintainer: keep aws-lc's integer SHA-1 on x86_64 CPUs without SSSE3, or drop it for portable SHA-1 (about 1.25x slower there)?
  - Keep it (Recommended) - `AGENTS.md` protects gaps above 10% until a simpler replacement matches
  - Drop it - one less unproven path, at a target-specific exception to the 10% rule

## Related

- [Simplify x86_64 and aarch64 runtime CPU dispatch to clean monotonic tiers](/quest/m1/simplify-cpu-dispatch.md) - sibling hot-path dispatch simplification
- [Extract rind/src/low into a workspace crate rind-low](/quest/m0/dev-speed/extract-rind-low.md) - benefits from fewer custom cfgs in `build.rs`
- [The portable backend runs on targets without atomic compare-and-swap](/quest/m4/no-cas-embedded-targets.md) - preserves `portable` embedded compatibility
