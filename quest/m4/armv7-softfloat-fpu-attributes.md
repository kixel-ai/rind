# [S] Restore soft-float .fpu attributes on soft-float ARMv7 targets

## Goal

Restore `.fpu softvfp` instead of `.fpu vfpv3` after `.fpu neon` in ARMv7 `global_asm!` blocks (and the `rind_abi_check` trampoline in `rind/src/low/abi/arm.rs`) on soft-float ARMv7 targets without baseline VFP — such as `armv7a-none-eabi`, `armv7r-none-eabi`, and `armv7-unknown-linux-{gnu,musl,uclibc}eabi` — so ELF `.ARM.attributes` in `librind.rlib` does not falsely stamp `Tag_FP_arch = VFPv3`, and verify the object attributes in CI.

Non-goals: changing 32-bit ARM `libc::getauxval` runtime detection on Linux/Android, adding FreeBSD `elf_aux_info` runtime detection on 32-bit ARM, adding compile-time ARMv7 `neon`/`aes`/`sha2` detection (unstable on Rust 1.98.1 per `UPSTREAM.md`), or routing Cortex-M / Windows-ARM targets to `portable` (tracked separately in `/quest/m0/arm-target-routing-and-mul16.md`).

## Plan

Root cause:
All ten production `global_asm!` modules in `rind/src/low/arm/` (`aesv8_armx.rs`, `chacha_armv4.rs`, `curve25519.rs`, `ghash_armv4.rs`, `ghashv8_armx.rs`, `keccak1600_armv4.rs`, `mont.rs`, `poly1305_arm.rs`, `sha_armv4.rs`, `vpaes_armv7.rs`) switch to `.fpu neon` to assemble runtime-dispatched NEON/crypto-ext routines and then unconditionally emit `.fpu vfpv3` at the end of the block (and the `#[cfg(all(rind_abi_check, rind_std))]` trampoline in `rind/src/low/abi/arm.rs:98` emits `.fpu vfpv3` without restoring soft-float afterward). That assumes every ARMv7 target has baseline VFPv3, which holds on hard-float `eabihf` targets and Android's softfp ABI (`armv7-linux-androideabi`), but does **not** hold on soft-float no-VFP targets (`armv7a-none-eabi`, `armv7r-none-eabi`, `thumbv7a-none-eabi`, `thumbv7r-none-eabi`, `armv7-unknown-linux-{gnu,musl,uclibc}eabi`). On those targets, `.fpu vfpv3` stamps `Tag_FP_arch = VFPv3` into the `.ARM.attributes` section of `librind.rlib`'s objects (`sh/tasks/cross.sh:55` only runs `cargo build --lib` on `armv7a-none-eabi` and never inspects `.ARM.attributes` or links a soft-float binary).

Implementation steps:
1. **Emit `rind_arm_softvfp` in `rind/build.rs`**:
   - Declare `cargo::rustc-check-cfg=cfg(rind_arm_softvfp)` in `rind/build.rs`.
   - Emit `rind_arm_softvfp` for `rind_backend = "arm"` targets whose ABI is soft-float without baseline VFP: `CARGO_CFG_TARGET_ABI == "eabi"` and not Android (`os != "android"`) or OpenHarmony (`env != "ohos"`), covering `armv7a-none-eabi`, `armv7r-none-eabi`, `thumbv7a-none-eabi`, `thumbv7r-none-eabi`, `armv7-unknown-linux-gnueabi`, `armv7-unknown-linux-musleabi`, `armv7-unknown-linux-uclibceabi`, `armv7a-nuttx-eabi`, `armv7a-kmc-solid_asp3-eabi`, and `armv7-unknown-trusty` (stable Rust hides `vfp2`/`vfp3` from `cfg!(target_feature)` per `UPSTREAM.md`). Confirm against rustc's target definitions that Android (`armv7-linux-androideabi`, `thumbv7neon-linux-androideabi`) and `eabihf` targets do not set `rind_arm_softvfp`.
2. **Restore target-accurate `.fpu` attributes across `rind/src/low/arm/` and `rind/src/low/abi/arm.rs`**:
   - Add a small shared helper macro in `rind/src/low/arm/mod.rs` (used across all ten `rind/src/low/arm/*.rs` `global_asm!` modules, plus a trailing restore in `rind/src/low/abi/arm.rs`'s `naked_asm!`) that emits `.fpu softvfp` when `cfg!(rind_arm_softvfp)` and `.fpu vfpv3` otherwise.
   - Confirm with `llvm-readobj --arch-specific` on `armv7a-none-eabi` that neither `Tag_FP_arch` nor `Tag_Advanced_SIMD_arch` claims VFPv3/NEON (emitting explicit `.eabi_attribute` resets if LLVM keeps `Tag_Advanced_SIMD_arch` after `.fpu softvfp`).
3. **Add CI verification and unit tests**:
   - In `sh/tasks/cross.sh`, inspect the built `armv7a-none-eabi` `librind.rlib` objects with `llvm-ar x` + `llvm-readobj --arch-specific` and fail if any object stamps `Tag_FP_arch` or `Tag_Advanced_SIMD_arch` requiring VFP or NEON.
   - Add unit tests for `build.rs`'s `rind_arm_softvfp` classification (`armv7a-none-eabi`, `armv7r-none-eabi`, `armv7-unknown-linux-gnueabi`, `armv7-unknown-linux-musleabi` vs `armv7-unknown-linux-gnueabihf`, `armv7-linux-androideabi`, `armv7-unknown-freebsd`).
   - Validate with `just ci`, `just armv7`, and `CHECK_MODULES='cross' just ci`.

## Related

- [Fix ARM Cortex-M and Windows-ARM backend routing and 26-bit Poly1305 mul16](/quest/m0/arm-target-routing-and-mul16.md) - sibling `rind/build.rs` ARM target-classification work
- [Extract rind/src/low into a single internal rind-low crate](/quest/m4/extract-rind-low.md) - carries `rind/build.rs` cfgs into `rind-low`
