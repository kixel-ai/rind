# [S] Fix ARM Cortex-M and Windows-ARM backend routing and 26-bit Poly1305 mul16

## Goal

Collapse `rind/build.rs`'s `armv7_or_later()` and `poly1305_half()` into one tested target-capability table that routes ARMv7-M, ARMv8-M, and non-ELF ARM targets (such as `thumbv7a-pc-windows-msvc`) to the `portable` backend, enables `rind_mul16` for the 26-bit Poly1305 (`generic::poly1305_32`) on Cortex-M3 (`v7m`) and Cortex-M23 (`v8m.base`), and documents Cortex-M3/M23's remaining non-constant-time multiplications (X25519, NIST curves, RSA, and HACL\* one-shot Poly1305) in `docs/platforms.md`.

Non-goals: adding Cortex-M or Windows-ARM CI execution runners, adding Thumb-only or PE/COFF 32-bit ARM assembly, making X25519/NIST/RSA/HACL\* Poly1305 constant-time on Cortex-M3/M23, adding compile-time `ENABLED` feature checks to `arm/cpu.rs` (32-bit ARM `neon`/`aes`/`sha2` target features are unstable and hidden from `cfg!(target_feature = ...)` on stable Rust 1.98.1; see `UPSTREAM.md` and [rust-lang/rust#150246](https://github.com/rust-lang/rust/issues/150246)), or extracting `rind-low` (tracked separately in `/quest/m4/extract-rind-low.md`).

## Plan

Culprit PRs: [kixel-ai/rind#1572](https://github.com/kixel-ai/rind/pull/1572) added `poly1305_half()` skipping `v7m` and `v8m.base` on the false assumption they safely use the `arm` backend, and [kixel-ai/rind#2642](https://github.com/kixel-ai/rind/pull/2642) added `thumbv6m` without fixing `armv7_or_later()`. Today `armv7_or_later()` routes `thumbv7m-none-eabi`, `thumbv7em-none-eabi{,hf}`, `thumbv8m.base-none-eabi`, `thumbv8m.main-none-eabi{,hf}`, and `thumbv7a-pc-windows-msvc` to `rind_backend = "arm"`, which unconditionally emits A32 `.code 32` instructions, ELF `.type` directives, and unaligned `str` stores in `arm/cpu.rs::zero_bytes`; even with `--cfg rind_portable`, `v7m` and `v8m.base` miss `rind_mul16`, leaving the 26-bit Poly1305 (`generic::poly1305_32`) on early-terminating `umull` / `__aeabi_lmul` on Cortex-M3/M23. Note that `rind_mul16` only covers `generic::poly1305_32` (`rind/src/low/generic/mul16.rs:3-7`); one-shot Poly1305 on 32-bit targets without `rind_poly1305_32` runs HACL\*'s `mac_poly1305`, and X25519, the NIST curves, and RSA still use operand-dependent multiplies on Cortex-M3/M23.

Decided 2026-12-24 (maintainer, `/quest-plan`): ✅ unify backend selection and `poly1305_half` into one pure target-capability table in `rind/build.rs` with exhaustive triple tests (before `extract-rind-low` duplicates `build.rs`), and drop the `arm/cpu.rs` `ENABLED` step after verifying `rustc --print cfg --target armv7a-none-eabi -C target-feature=+neon,+aes,+sha2` emits zero stable `target_feature` cfgs on Rust 1.98.1.

Implementation steps:
1. **Unify `rind/build.rs` ARM target classification**:
   - Parse ARM/Thumb triple architecture names (`arm*`, `thumb*`, with optional `eb`) into structured profile + version + OS/object-format facts.
   - Select `rind_backend = "arm"` only when little-endian, not `--cfg rind_portable`, ARM version `>= 7`, **not** an M-profile (`*m`, `*em`, `*m.base`, `*m.main`, etc.), and ELF object format (excluding `windows` / Mach-O targets such as `thumbv7a-pc-windows-msvc`).
   - Update `poly1305_half()` so `"v6m" | "v7m" | "v8m.base"` return `Some(Half::Plain)` (enabling `rind_mul16` in `generic::poly1305_32` on Cortex-M0/M0+/M1/M3/M23), keeping `"v4t" | "v5te"` and unversioned Android on `Some(Half::Top)`, and keeping `"v7em" | "v8m.main"` (Cortex-M4/M7/M33 single-cycle `umull`) and A/R-profile ARMv6+ on `None`.
   - Add unit tests (shared via `#[path]` or a small build-script test harness) asserting exact `(backend, half)` outputs across all Rust Tier-1/2/3 ARM/Thumb triples (`armv7-unknown-linux-gnueabihf`, `armv7-linux-androideabi`, `thumbv7neon-unknown-linux-gnueabihf`, `armv7a-none-eabi`, `thumbv6m-none-eabi`, `thumbv7m-none-eabi`, `thumbv7em-none-eabi`, `thumbv7em-none-eabihf`, `thumbv8m.base-none-eabi`, `thumbv8m.main-none-eabi`, `thumbv8m.main-none-eabihf`, `thumbv7a-pc-windows-msvc`, `arm-unknown-linux-gnueabihf`, `arm-linux-androideabi`, `armeb-unknown-linux-gnueabi`).
2. **Update `docs/platforms.md`**:
   - Clarify that the `arm` backend targets little-endian A/R-profile ARMv7+ ELF targets, while Cortex-M (`thumbv7m`, `thumbv7em`, `thumbv8m.*`) and Windows ARM run the portable backend.
   - Explicitly list Cortex-M3 (`thumbv7m`: early-terminating `umull`/`smull`/`umlal`/`smlal`) and Cortex-M23 (`thumbv8m.base`: no `umull`, uses `__aeabi_lmul`) in the non-constant-time cores section, stating clearly that `rind_mul16` only mitigates the 26-bit Poly1305 (`generic::poly1305_32`, used by `aead::Sealer` or with `--cfg rind_poly1305_32`), while one-shot HACL\* Poly1305, X25519, NIST curves, and RSA still execute operand-dependent multiplies on those cores.
3. **Validation**:
   - Run `just ci`, `just armv7`, and cross-`cargo check` for `thumbv7m-none-eabi`, `thumbv7em-none-eabihf`, `thumbv8m.base-none-eabi`, and `armv7a-none-eabi` (with `getrandom` custom backend as `admin/ct-vartime` does for `thumbv6m-none-eabi`).

## Related

- [Extract rind/src/low into a single internal rind-low crate](/quest/m4/extract-rind-low.md) - packages this target-selection logic into both `rind` and `rind-low`
- [Harden low-level CT barriers, CPUID XCR0 checks, and Apple Silicon Linux DIT](/quest/m2/ct-barrier-cpuid-dit-hardening.md) - companion target/CPU hardening
