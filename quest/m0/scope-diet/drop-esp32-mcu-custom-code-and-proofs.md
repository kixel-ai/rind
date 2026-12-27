# [S] Drop ESP32-S3 / Xtensa custom crypto paths, proofs, and refuse Xtensa builds

## Goal

Remove ESP32-S3 / Xtensa-specific crypto routines, CI checks, Nix shells, and Xtensa-only proofs, refuse `target_arch = "xtensa"` at compile time (so esp-LLVM's secret-dependent `u64` carry branch can never compile into portable Poly1305), and preserve the general 32-bit portable proof family (`benchmarks/verified.toml`'s 32-bit portable rows and `WordCast` in `ModelCheck.lean`).

Non-goals: breaking `#![no_std]` compilation of `rind` on supported embedded targets (such as `thumbv6m-none-eabi` or `x86_64-unknown-none`), dropping the general 32-bit portable proofs (`Rind.Mcu.*` theorems cited by `arch = "portable"` in `benchmarks/verified.toml` and `Rind.Mcu.WordCast` imported by `proofs/Rind/SpecTest/ModelCheck.lean:6`), or silently compiling secret-dependent carry branches on Xtensa.

## Plan

Decided 2026-12-27 (maintainer, `/quest-plan` first-principles audit + PR #3033 review): ✅ refuse `target_arch = "xtensa"` at compile time via `compile_error!` (ending ESP32-S3 support rather than silently compiling esp-LLVM's secret-dependent `u64` carry branch or maintaining Xtensa-specific Poly1305/CI/flake tooling) and delete all Xtensa/ESP32-S3-only code, proofs, CI, and Nix shells while keeping shared 32-bit portable routines (`sha512_rolled.rs`, rolled `HChaCha20`) and the general 32-bit portable proof family intact (rejected: keeping the Xtensa split-sum Poly1305 path and `admin/esp32s3-poly1305` scan; routing Xtensa to HACL*'s `u64` Poly1305 with a secret branch; deleting shared 32-bit portable proofs).

Implementation steps:

1. **Refuse Xtensa & drop Xtensa/ESP32-S3-only Rust paths:**
   - Add a `#[cfg(target_arch = "xtensa")] compile_error!(...)` guard in `rind/src/low/portable/mod.rs` (beside the existing 32-bit RISC-V no-`m` guard) and remove `#![cfg_attr(target_arch = "xtensa", feature(asm_experimental_arch))]` in `rind/src/lib.rs`.
   - Remove strictly Xtensa/ESP32-S3-only paths in `rind/build.rs` and `rind/src/low/{portable,generic}/`: ESP32-S3 IRAM SHA-256, `#[cfg(target_arch = "xtensa")]` / ESP-IDF `rind_poly1305_32` routing, and Xtensa-only `reduce_split` / `add_s_split` paths in `poly1305_32.rs`.
   - **Keep** shared 32-bit portable routines that non-Xtensa 32-bit targets use: `rind/src/low/generic/sha512_rolled.rs` (selected by `rind/src/low/portable/sha.rs:48-52` on all 32-bit bare-metal targets and backing published portable proofs via `proofs/Rind/Mcu/Sha512Entry.lean:3`), rolled `HChaCha20` (`rind/src/low/generic/chacha20.rs:169-173`, selected on every 32-bit portable target), and `poly1305_32.rs`'s non-Xtensa paths used by 32-bit `aead::Sealer` or `rind_mul16`.
2. **Prune Xtensa-only proofs & CI while preserving 32-bit portable proofs:**
   - Keep the general 32-bit portable translation and proofs (preserving `Sha512Rolled`/`Sha512Entry`, rolled `HChaCha20`, `WordCast` imported by `proofs/Rind/SpecTest/ModelCheck.lean:6`, and every non-Xtensa 32-bit portable theorem cited by `arch = "portable"` in `benchmarks/verified.toml`), deleting only Xtensa-only split-sum Poly1305 proofs (`Poly1305Split` and Xtensa-only `McuCheck` cases).
   - Delete `.github/workflows/esp32s3-poly1305.yml`, `admin/esp32s3-poly1305`, `sh/tasks/esp32s3-poly1305.sh`, and the `esp32s3` dev shell in `flake.nix`.
   - Update `quest.toml`, `ALGORITHMS.md`, `docs/platforms.md` (document Xtensa as refused at compile time due to esp-LLVM's secret-dependent `u64` carry branch), `proofs/README.md`, `proofs/docs/trust-base.md`, `admin/prove`, `admin/ledger`, and `UPSTREAM.md` (delete the two `esp LLVM` workaround entries).
3. **Verify:**
   - Run `just ci`, `just prove lean --changed` (confirming `ModelCheck.lean`, `Sha512Entry`, and every `arch = "portable"` entry in `benchmarks/verified.toml` still pass), `admin/ledger check`, and verify `no_std` builds on `thumbv6m-none-eabi` and `x86_64-unknown-none` still pass.
