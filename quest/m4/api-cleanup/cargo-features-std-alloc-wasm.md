# [L] Explicit additive std, alloc, and wasm_js Cargo features

## Goal

Make `rind`'s Cargo feature graph strictly additive, orthogonal, and hazard-free under Cargo feature unification, and remove onboarding cliffs for `#![no_std]` and browser WASM consumers:

- Replace `rind/build.rs`'s `rind_std` OS/env auto-detection heuristic with an explicit additive `std = ["alloc"]` Cargo feature (enabled by default), so `#![no_std]` binaries targeting Linux or `wasm32-unknown-unknown` never have `extern crate std` forced into their build, while keeping AArch64 runtime CPU detection working without `std` across every hosted OS that `std_detect` probes today (Linux, Android, Apple, Windows, FreeBSD, OpenBSD — plus DIT on Linux, Android, and Apple per `docs/platforms.md`) so `no_std` adapters (`rind-ring`, `rind-aws-lc-rs`) never silently regress.
- Add an explicit additive `alloc = ["curve25519-dalek/alloc"]` Cargo feature (or `alloc = []` if `curve25519-dalek` has already been retired; enabled by default) gating heap-only APIs (`Boxed`, `encoding::{Pkcs8, Spki}`, `rind::KeyPair`, `rsa`, `ml_dsa`, `slh_dsa`, `argon2`, `kem`, PQ `hpke`) and adding a no-alloc fallback for AVX-512 VG AES-GCM tables (building on [pbkdf2-vg-verify-no-alloc](/quest/m0/pbkdf2-vg-verify-no-alloc.md), which removes `alloc::vec!` from `pbkdf2::verify`), so symmetric crypto (`aead`, `cipher`, `key_wrap`, `digest`, `hmac`, `hkdf`, `pbkdf2`, `constant_time`) and classical ECC (`agreement`, `ed25519`, `ecdsa` without owned DER export) link in allocator-free `#![no_std]` binaries across x86_64, aarch64, ARMv7, and portable/MCU targets — and `rind-ring` with `default-features = false` links without a global allocator, matching upstream `ring`.
- Add an opt-in `wasm_js = ["getrandom/wasm_js"]` feature on `rind` (wired into `rind-ring`'s existing `wasm32_unknown_unknown_js` feature, and documented directly as `rind/wasm_js` for `rind-rustls` and other adapters without adding non-upstream adapter features) so browser WASM callers do not have to add a direct `getrandom` dependency.

All workspace crates, `sh/powerset.sh`, `admin/wasm-fixture`, bare-metal `no_std` checks, and `just ci` pass.

Non-goals: adding a `fips` feature, adding a subtractive `proof` feature (deleted on 2026-12-25), moving `__ctgrind` off Cargo features (completed earlier in [delete-crabgrind](/quest/m2/delete-crabgrind.md) when `crabgrind` is deleted), or breaking `no_std + alloc` compatibility on `rind-rustls` / `rind-aws-lc-rs`.

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan`; reconciled across waves):
- ✅ Add explicit `std` (default), `alloc` (default, symmetric + classical ECC allocator-free), and opt-in `wasm_js`, relying on [delete-crabgrind](/quest/m2/delete-crabgrind.md) to move `__ctgrind` onto `--cfg rind_ctgrind` and [delete-libcrux-and-cfg-if-from-rind](/quest/m2/delete-libcrux-and-cfg-if-from-rind.md) to delete `libcrux-hacl-rs` beforehand (rejected: keeping `alloc` unconditional; keeping `build.rs`'s `rind_std` auto-detection; forwarding `libcrux-hacl-rs/alloc` or attempting to `--cfg`-gate `crabgrind` in `m4`).
- ✅ Delete the `proof` feature epic (`quest/m3/proof-feature/` and `quest/m3/proof-default-cutover.md`) rather than maintaining two feature-gated API surfaces (`proof` vs `!proof`).

Implementation steps:

1. **Explicit `std` feature & AArch64 `no_std` CPU/DIT detection (`rind/Cargo.toml`, `rind/build.rs`, `rind/src/`):**
   - Add `std = ["alloc"]` to `rind/Cargo.toml` (in `default`). Replace `cfg(rind_std)` with `cfg(feature = "std")` for `extern crate std`, `RIND_CPU_DISABLE_*` debug overrides, `rind_abi_check` host tests, and `rind_lazy_der`, and remove `rind_std` emission and `check-cfg` from `rind/build.rs`.
   - Keep AArch64 runtime CPU detection (`rind/src/low/aarch64/cpu.rs` and `rind/src/low/cpu.rs`) matching `std::arch::is_aarch64_feature_detected!` when `not(feature = "std")` across every hosted OS that `std_detect` probes today:
     - Linux and Android: `libc::getauxval(AT_HWCAP)` / `AT_HWCAP2` in `#![no_std]` (`aes`, `pmull`, `sha2`, `sha3`, `sve2`, `dit`; mirroring `rind/src/low/arm/cpu.rs`, using `libc = { version = "0.2", default-features = false }`).
     - Apple (macOS/iOS): `#![no_std]` `libc::sysctlbyname` / baseline guarantees (`aes`, `pmull`, `sha2`, `sha3`, `dit`, `sb`).
     - Windows (`aarch64-pc-windows-*`, CI-tested on `windows-11-arm`): `#![no_std]` `extern "system"` binding to `kernel32::IsProcessorFeaturePresent` for the features `std_detect` maps on Windows (`aes`, `pmull`, `sha2`, `sha3`, `sve2`; Windows does not expose DIT per `docs/platforms.md`, so DIT stays safely off there as today).
     - FreeBSD and OpenBSD: `#![no_std]` `libc::elf_aux_info` / `libc::sysctl` for the features `std_detect` probes there (without DIT, matching `docs/platforms.md`).
     - Bare-metal / OS-less targets (`none`, `uefi`) and OSes without a `std_detect` runtime backend (such as NetBSD, Fuchsia, QNX, and VxWorks) use `std::arch::is_aarch64_feature_detected!` when `feature = "std"` is enabled and compile-time `cfg!(target_feature = ...)` when `!std`. That guarantees `rind-ring` (default features without `std`) and `rind-aws-lc-rs` (no `std` feature) keep full hardware AES/SHA2/SHA3/SVE2 detection on every hosted AArch64 OS `std_detect` supports (Linux, Android, macOS/iOS, Windows, FreeBSD, OpenBSD) and DIT detection on Linux, Android, and Apple.
   - Update every adapter's `rind` dependency explicitly so none loses `std` or `alloc`:
     - `std`-only adapters (`rind-rcgen`, `rind-dimpl`, `rind-str0m`, `rind-jsonwebtoken`, `rind-object-store`): `rind = { ..., default-features = false, features = ["std"] }`.
     - `rind-rustls`: `rind = { ..., default-features = false, features = ["alloc", "ml-dsa"] }` and `std = ["rustls/std", "rind/std"]`.
     - `rind-ring`: `rind = { ..., default-features = false }`, `alloc = ["rind/alloc"]`, and `std = ["alloc", "rind/std"]`.
     - `rind-aws-lc-rs`: `rind = { ..., default-features = false, features = ["alloc", "ml-dsa"] }` (preserving `no_std + alloc` while AArch64 Linux/Android/Apple/Windows/FreeBSD/OpenBSD retain `no_std` runtime detection matching `std_detect`).
2. **Explicit `alloc` feature, portable/ARM32 deps & no-alloc fallbacks:**
   - Gate `extern crate alloc;` in `rind/src/lib.rs` on `#[cfg(feature = "alloc")]`, and route remaining portable/ARM32 dependencies through it: if `curve25519-dalek` is still present in `[target.'cfg(...)'.dependencies]`, remove `"alloc"` from its unconditional feature list and define `alloc = ["curve25519-dalek/alloc"]` (without `?`, since it is a non-optional target-specific dependency); if `curve25519-dalek` has already been retired, define `alloc = []`. Because `alloc` stays in `default`, default builds and `admin/prove dalek` keep `curve25519-dalek`'s exact checked feature set (`alloc`, `precomputed-tables`, `zeroize`).
   - Gate every heap-requiring public module and type behind `#[cfg(feature = "alloc")]`: `Boxed`, `encoding::{Pkcs8, Spki}`, `rind::KeyPair` (holds `Boxed<rsa::KeyPair>`), `rsa`, `ml_dsa` (`ml-dsa = ["alloc"]`), `slh_dsa` (`slh-dsa = ["alloc"]`, if not yet removed by [PR #2739](https://github.com/kixel-ai/rind/pull/2739)), `argon2` (if not yet removed by [PR #2737](https://github.com/kixel-ai/rind/pull/2737)), `kem`, and `hpke` (or its PQ variants / owned buffers).
   - Provide a no-alloc fallback for the remaining heap site inside otherwise no-alloc symmetric primitives: skip the AVX-512 `Box`-allocated VG prepared table in `rind/src/low/x86_64/aes_gcm_vg.rs` when `!alloc` (falling back to the stack AES-GCM kernels); `rind/src/mid/pbkdf2_vg.rs`'s `alloc::vec!` is removed beforehand by [pbkdf2-vg-verify-no-alloc](/quest/m0/pbkdf2-vg-verify-no-alloc.md).
   - Update `rind-ring` so `default-features = false` (without `alloc`) removes `extern crate alloc;` completely, matching upstream `ring`.
   - Add a CI fixture that **links a final `#![no_std]` binary** with no `#[global_allocator]` against `rind` (`--no-default-features`) and `rind-ring` (`--no-default-features`) on both a native/x86_64 and a portable/MCU target (e.g. `thumbv7em-none-eabihf` or `riscv32imac-unknown-none-elf`), since `cargo build --lib` alone does not catch missing global allocators.
3. **Opt-in `wasm_js` feature:**
   - Add `wasm_js = ["getrandom/wasm_js"]` to `rind/Cargo.toml`, wire `rind-ring`'s existing `wasm32_unknown_unknown_js = ["rind/wasm_js"]` (dropping `rind-ring`'s duplicate optional `getrandom` dep), and keep `rind-rustls` free of non-upstream features per `.claude/rules/adapters.md` — document enabling `rind = { version = "...", default-features = false, features = ["wasm_js"] }` in `admin/wasm-fixture`, `docs/randomness.md`, and `docs/platforms.md`.
4. **Validation:**
   - Update `sh/powerset.sh` and `docs/platforms.md`.
   - Run `just ci`, `sh/powerset.sh`, `just wasm`, `admin/prove dalek` (if `curve25519-dalek` is still present, confirming default feature parity), and the allocator-free `#![no_std]` binary link check.
   - Mark the PR as breaking (`feat!:`) for making `std` and `alloc` explicit default features (`default-features = false` callers that need `std` or `alloc` now pass `features = ["std"]` or `features = ["alloc"]`).

## Required

- [Remove heap allocation from AArch64 VG PBKDF2 verify](/quest/m0/pbkdf2-vg-verify-no-alloc.md) - removes `alloc::vec!` from `rind/src/mid/pbkdf2_vg.rs` so AArch64 PBKDF2 links allocator-free
- [Delete libcrux-hacl-rs, libcrux-macros, and cfg-if from rind](/quest/m2/delete-libcrux-and-cfg-if-from-rind.md) - removes `libcrux-hacl-rs` before wiring `alloc` so `rind` never forwards `libcrux-hacl-rs/alloc`
- [Delete crabgrind and use internal Valgrind client requests](/quest/m2/delete-crabgrind.md) - removes `crabgrind` and moves `__ctgrind` off Cargo features onto `--cfg rind_ctgrind` before finalizing `rind`'s feature surface

## Related

- [Extract rind/src/low into a single internal rind-low crate](/quest/m4/extract-rind-low.md) - mirrors `std`/`alloc` features instead of `build.rs` `rind_std` if `rind-low` lands after this
- [Clean up rind's pre-1.0 public API for safety, footprint, and consistency](/quest/m4/api-cleanup/README.md) - coordinates pre-1.0 breaking changes
