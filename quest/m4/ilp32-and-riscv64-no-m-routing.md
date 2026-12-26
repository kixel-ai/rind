# [S] Stop routing ILP32 x86_64/aarch64 to LP64 asm and reject riscv64 without M

## Goal

Stop `rind/build.rs` from selecting the LP64 `x86_64` or `aarch64` assembly backends on 32-bit-pointer ILP32 targets (`x86_64-unknown-linux-gnux32`, `arm64_32-apple-watchos`, `aarch64-unknown-linux-gnu_ilp32`) — applying the `## Waiting` policy choice between `portable` fallback and `compile_error!` — and extend `rind/src/low/portable/mod.rs`'s compile-time refusal of RISC-V without the `M` multiply extension from `riscv32` to `riscv64` as well.

Non-goals: adding ILP32 x86_64/aarch64 assembly backends, supporting RISC-V `Zmmul` without `M` (blocked on Rust stabilizing `cfg(target_feature = "zmmul")` per `UPSTREAM.md`), or changing 32-bit ARM Cortex-M routing (tracked separately in `/quest/m0/arm-target-routing-and-mul16.md`).

## Plan

Root causes:
1. `rind/build.rs:103-112` selects `rind_backend = "x86_64"` whenever `arch == "x86_64" && little && !forced && enabled("sse2")` and `rind_backend = "aarch64"` whenever `arch == "aarch64" && little && !forced && enabled("neon")`, without checking `CARGO_CFG_TARGET_POINTER_WIDTH == "64"`. On ILP32 targets (`x86_64-unknown-linux-gnux32`, `arm64_32-apple-watchos`, `aarch64-unknown-linux-gnu_ilp32`), `build.rs` selects the 64-bit assembly backend alongside `rind_limb = "32"`, compiling LP64 assembly (`s2n-bignum`, `aws-lc`, `VG`, `zero_bytes`, `ct_compare_16`, `extern "sysv64"`/`"C"` wrappers assuming 64-bit pointers and `usize`) against 32-bit pointers and `usize`. `rind/Cargo.toml:52` (portable dependencies) and `rind/Cargo.toml:82` (portable `sha2` dev-dependency) repeat the same cfg without `not(target_pointer_width = "64")`. (`fuzz/build.rs` is already a symlink to `../rind/build.rs`, so updating `rind/build.rs` updates it automatically.)
2. `rind/src/low/portable/mod.rs:17-20` rejects `#[cfg(all(target_arch = "riscv32", not(target_feature = "m")))]` because software `__mulsi3`/`__muldi3` loops over secret operand bits in variable time, but does not reject `target_arch = "riscv64"` without `m` (e.g., `riscv64i-unknown-none-elf` or `-C target-feature=-m`), allowing 64-bit RISC-V builds without hardware multiply to silently lower secret multiplies to variable-time `__muldi3`/`__multi3`.

Implementation steps:
1. **Apply the `## Waiting` policy for ILP32 `x86_64` and `aarch64` targets**:
   - In `rind/build.rs`, read `CARGO_CFG_TARGET_POINTER_WIDTH` once before backend selection (`let width64 = width == "64";`) and require `width64` in the `"x86_64"` and `"aarch64"` match arms so LP64 assembly is never selected on 32-bit-pointer targets.
   - If routing to `portable` (recommended): mirror `not(target_pointer_width = "64")` in the portable `[target.'cfg(...)'.dependencies]` (`rind/Cargo.toml:52`) and portable `sha2` `[target.'cfg(...)'.dev-dependencies]` (`rind/Cargo.toml:82`) predicates so ILP32 targets receive `rind_backend = "portable"` and `rind_limb = "32"`.
   - If rejecting with `compile_error!`: add an explicit `compile_error!` guard in `rind/src/low/mod.rs` for `all(any(target_arch = "x86_64", target_arch = "aarch64"), not(target_pointer_width = "64"))`.
2. **Extend RISC-V no-M `compile_error!` to `riscv64`**:
   - Update `rind/src/low/portable/mod.rs:17-20` to `#[cfg(all(any(target_arch = "riscv32", target_arch = "riscv64"), not(target_feature = "m")))]` with a message covering both 32-bit and 64-bit RISC-V.
   - Add a negative `cargo check` for `riscv64` with `-C target-feature=-m` in `sh/tasks/cross.sh` alongside the existing `riscv32` check (using `riscv64gc-unknown-linux-gnu` or `riscv64imac-unknown-none-elf`, verifying the exact `compile_error!` text).
3. **Tests and documentation**:
   - Add unit tests for `build.rs` target selection covering `x86_64-unknown-linux-gnux32` and `arm64_32-apple-watchos` alongside LP64 `x86_64` and `aarch64` targets.
   - Document the ILP32 `x86_64`/`aarch64` behavior and the `riscv64` no-`M` refusal in `docs/platforms.md`.
   - Validate with `just ci` and `CHECK_MODULES='cross' just ci`.

## Waiting

- Maintainer: How should `rind` handle ILP32 `x86_64` and `aarch64` targets (`x86_64-unknown-linux-gnux32`, `arm64_32-apple-watchos`) once LP64 assembly selection requires `target_pointer_width = "64"`?
  - Route ILP32 `x86_64`/`aarch64` to the `portable` backend with `rind_limb = "32"` and mirror `not(target_pointer_width = "64")` in `rind/Cargo.toml` (Recommended) - matches how `rind/build.rs` already falls back to pure-Rust `portable` on every other Tier-3 target (`armeb`, `powerpc`, `loongarch64`, `mips`) with zero extra assembly maintenance
  - Reject ILP32 `x86_64`/`aarch64` with `compile_error!` (as for RISC-V without `M`) - avoids claiming working builds on Tier-3 ILP32 targets that CI never runs, while still failing fast instead of miscompiling LP64 assembly

## Related

- [Fix ARM Cortex-M and Windows-ARM backend routing and 26-bit Poly1305 mul16](/quest/m0/arm-target-routing-and-mul16.md) - sibling `rind/build.rs` target-routing fix for 32-bit ARM
- [Extract rind/src/low into a single internal rind-low crate](/quest/m4/extract-rind-low.md) - mirrors `rind/build.rs` backend selection when extracted
