# [M] Explicit additive alloc and wasm_js Cargo features

## Goal

Remove onboarding cliffs for allocator-free `#![no_std]` and browser WASM consumers without inflating unsafe OS-detection TCB:

- Add an explicit additive `alloc = ["curve25519-dalek/alloc"]` Cargo feature (or `alloc = []` once `curve25519-dalek` is retired; enabled by default) gating heap-only APIs (`Boxed`, `encoding::{Pkcs8, Spki}`, `rind::KeyPair`, `rsa`, `ml_dsa`, `slh_dsa`, `argon2`, `kem`, PQ `hpke`) and adding a no-alloc fallback for AVX-512 VG AES-GCM tables, so symmetric crypto (`aead`, `cipher`, `key_wrap`, `digest`, `hmac`, `hkdf`, `pbkdf2`, `constant_time`) and classical ECC (`agreement`, `ed25519`, `ecdsa` without owned DER export) build without a global allocator — and `rind-ring` with `default-features = false` drops `extern crate alloc`, matching upstream `ring`.
- Add an opt-in `wasm_js = ["getrandom/wasm_js"]` feature on `rind` (wired into `rind-ring`'s existing `wasm32_unknown_unknown_js` feature, dropping `rind-ring`'s duplicate optional `getrandom` dep, and documented directly as `rind/wasm_js` for `rind-rustls` and other adapters without adding non-upstream adapter features) so browser WASM callers do not have to add a direct `getrandom` dependency.

All workspace crates, `sh/powerset.sh`, `admin/wasm-fixture`, bare-metal `no_std` checks, and `just ci` pass.

Non-goals: replacing `rind/build.rs`'s `rind_std` OS detection with an explicit `std` feature or hand-rolling unsafe `#![no_std]` AArch64 `std_detect` FFI across 6 operating systems (`kernel32::IsProcessorFeaturePresent`, `sysctlbyname`, `elf_aux_info`, `sysctl`, `getauxval` — trimmed in W8-P7 because `build.rs` already disables `std` on `none`, `uefi`, and `linux-none` while letting `rind-ring` and `rind-aws-lc-rs` inherit `std_detect` on hosted OSes with zero unsafe OS FFI), adding a separate bare-metal binary-link CI fixture crate, adding a `fips` feature, moving `__ctgrind` off Cargo features (completed earlier in [delete-crabgrind](/quest/m2/delete-crabgrind.md)), or breaking `no_std + alloc` compatibility on `rind-rustls` / `rind-aws-lc-rs`.

## Plan

Trimmed 2026-12-26 (W8-P7 adversarial audit, narrowing the 2026-12-25 feature audit):
- ✅ Add explicit additive `alloc` (default-on, symmetric + classical ECC allocator-free) and opt-in `wasm_js = ["getrandom/wasm_js"]`, keeping `rind/build.rs`'s `rind_std` for hosted OS `std_detect` instead of hand-rolling 6-OS unsafe AArch64 CPU detection FFI, and relying on [delete-crabgrind](/quest/m2/delete-crabgrind.md) and [delete-libcrux-and-cfg-if-from-rind](/quest/m2/delete-libcrux-and-cfg-if-from-rind.md) beforehand (rejected: reimplementing `std_detect` across Linux/Android/Apple/Windows/FreeBSD/OpenBSD in unsafe `no_std` FFI just to replace `rind_std`; adding a dedicated bare-metal binary-link CI fixture crate; keeping `alloc` unconditional).

Implementation steps:

1. **Explicit `alloc` feature & adapter forwarding (`rind/Cargo.toml`, `rind/src/`, adapters):**
   - Add `alloc` to `[features]` and `default` in `rind/Cargo.toml`: if `curve25519-dalek` is still present in `[target.'cfg(...)'.dependencies]`, remove `"alloc"` from its unconditional feature list and define `alloc = ["curve25519-dalek/alloc"]`; if `curve25519-dalek` has already been retired, define `alloc = []`. Keep `ml-dsa = ["alloc"]` (and `slh-dsa = ["alloc"]` if still present).
   - Gate `extern crate alloc;` in `rind/src/lib.rs` and every heap-requiring public module/type on `#[cfg(feature = "alloc")]`: `Boxed`, `encoding::{Pkcs8, Spki}`, `rind::KeyPair`, `rsa`, `ml_dsa`, `slh_dsa` (if present), `argon2` (if present), `kem`, and `hpke` (or its heap-allocating parts).
   - Provide a no-alloc fallback for the AVX-512 `Box`-allocated VG prepared table in `rind/src/low/x86_64/aes_gcm_vg.rs` when `!alloc` (falling back to the stack AES-GCM kernels).
   - Update adapter `rind` dependencies explicitly:
     - `rind-ring`: `rind = { ..., default-features = false }`, `alloc = ["rind/alloc"]`, removing `extern crate alloc;` when `not(feature = "alloc")` to match upstream `ring`.
     - `rind-rustls`, `rind-aws-lc-rs`: `rind = { ..., default-features = false, features = ["alloc", "ml-dsa"] }`.
     - Remaining adapters (`rind-rcgen`, `rind-dimpl`, `rind-str0m`, `rind-jsonwebtoken`, `rind-object-store`): `rind = { ..., default-features = false, features = ["alloc"] }`.
2. **Opt-in `wasm_js` feature:**
   - Add `wasm_js = ["getrandom/wasm_js"]` to `rind/Cargo.toml`, wire `rind-ring`'s existing `wasm32_unknown_unknown_js = ["rind/wasm_js"]` (dropping `rind-ring`'s duplicate optional `getrandom` dep), and keep `rind-rustls` free of non-upstream features per `.claude/rules/adapters.md` — document enabling `rind = { version = "...", default-features = false, features = ["wasm_js"] }` in `admin/wasm-fixture`, `docs/randomness.md`, and `docs/platforms.md`.
3. **Validation:**
   - Update `sh/powerset.sh`, `sh/tasks/nostd.sh` (checking `rind --no-default-features` and `rind-ring --no-default-features` on `x86_64-unknown-none`), and `docs/platforms.md`.
   - Run `just ci`, `sh/powerset.sh`, `just wasm`, and `admin/prove dalek` (if `curve25519-dalek` is still present, confirming default feature parity).
   - Mark the PR as breaking (`feat!:`) for making `alloc` an explicit default feature (`default-features = false` callers that need heap APIs now pass `features = ["alloc"]`).

## Required

- [Delete libcrux-hacl-rs, libcrux-macros, and cfg-if from rind](/quest/m2/delete-libcrux-and-cfg-if-from-rind.md) - removes `libcrux-hacl-rs` before wiring `alloc` so `rind` never forwards `libcrux-hacl-rs/alloc`
- [Delete crabgrind and use internal Valgrind client requests](/quest/m2/delete-crabgrind.md) - removes `crabgrind` and moves `__ctgrind` off Cargo features onto `--cfg rind_ctgrind` before finalizing `rind`'s feature surface

## Related

- [Extract rind/src/low into a single internal rind-low crate](/quest/m4/extract-rind-low.md) - mirrors `alloc` feature across `rind-low` and `rind` if `rind-low` lands after this
- [Clean up rind's pre-1.0 public API for safety, footprint, and consistency](/quest/m4/api-cleanup/README.md) - coordinates pre-1.0 breaking changes
