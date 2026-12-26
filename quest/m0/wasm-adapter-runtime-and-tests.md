# [S] Fix rind-str0m wasm32 clock panic and unblock adapter wasm32 tests

## Goal

Fix the `wasm32-unknown-unknown` runtime panic in `rind-str0m`'s DTLS certificate generator (`time::OffsetDateTime::now_utc()` without `time/wasm-bindgen`) and gate `aws-lc-rs` dev-dependencies out of `target_family = "wasm"` in `rind-aws-lc-rs` and the remaining adapters that currently fail `cargo test --target wasm32-*`, running their non-differential tests on `wasm32-wasip2` and `wasm32-unknown-unknown`.

Non-goals: adding `rind/wasm_js` or explicit `alloc` Cargo features to `rind` (tracked in `/quest/m4/api-cleanup/cargo-features-std-alloc-wasm.md`), building C `aws-lc-sys` for WebAssembly, expanding CI to extra WASM/no_std targets (`wasm32-wasip1`, `wasm32v1-none`, unreleased `+wide-arithmetic`, or extra `nostd.sh --no-default-features` matrix rows — trimmed in W8-P7 to keep CI focused on `wasm32-wasip2` and `wasm32-unknown-unknown`), or changing the Lean/Aeneas portable proof scope for AES-GCM/HKDF mentioned in [kixel-ai/rind#2980](https://github.com/kixel-ai/rind/issues/2980).

## Plan

Decided 2026-12-26 (W8-P7 adversarial audit):
- ✅ Keep `time/wasm-bindgen` caller-supplied on `wasm32-unknown-unknown` (matching `getrandom/wasm_js` and `rustls-pki-types/web`): add it to `admin/wasm-fixture/Cargo.toml` and `rind-str0m`'s `wasm32-unknown-unknown` dev-dependencies, document it in `docs/platforms.md` and `rind-str0m/README.md`, and exercise `generate_certificate()` in a `wasm-bindgen-test` (rejected: enabling `time/wasm-bindgen` unconditionally inside `rind-str0m/Cargo.toml`, which couples non-JS `wasm32-unknown-unknown` hosts to `wasm-bindgen`/`js-sys`).
- ✅ Trim speculative `wasm32-wasip1` / `wasm32v1-none` / `+wide-arithmetic` / `nostd.sh` feature-matrix expansion out of this quest (rejected: growing `cross.sh` and `nostd.sh` for targets and unreleased Rust 1.101 flags nobody uses).

Root causes:
1. `rind-str0m/Cargo.toml:28` depends on `time = { version = "0.3", default-features = false, features = ["std"] }` without `wasm-bindgen`, and `rind-str0m/src/dtls.rs:93` calls `OffsetDateTime::now_utc()`. On `wasm32-unknown-unknown`, `time` without `wasm-bindgen` calls `std::time::SystemTime::now()`, which panics at runtime (`time not implemented on this platform`). `admin/wasm-fixture/Cargo.toml` omits `time/wasm-bindgen`, and `sh/wasm.sh` / `sh/tasks/wasm.sh` only run `cargo clippy --lib` on `rind-str0m` rather than executing its tests on `wasm32-unknown-unknown`.
2. `rind-aws-lc-rs/Cargo.toml:117` puts `aws-lc-rs` under `[target.'cfg(not(miri))'.dev-dependencies]` instead of `[target.'cfg(not(any(miri, target_family = "wasm")))'.dev-dependencies]` (unlike `rind/Cargo.toml:89`, `rind-ring/Cargo.toml:73`, `rind-rustls/Cargo.toml:45`, and `rind-tests`), breaking `cargo test` and `cargo clippy --tests` on `wasm32-wasip2` and `wasm32-unknown-unknown`. `rind-dimpl`, `rind-jsonwebtoken`, `rind-object-store`, `rind-rcgen`, and `rind-str0m` likewise list `aws-lc-rs` (or upstream `aws_lc_rs` features) unconditionally in `[dev-dependencies]`, preventing any of their non-differential tests from compiling or running on WebAssembly.

Implementation steps:
1. **Fix `rind-str0m` browser clock wiring and test it:**
   - Add `time = { version = "0.3", features = ["wasm-bindgen"] }` to `admin/wasm-fixture/Cargo.toml` and `rind-str0m`'s `[target.'cfg(all(target_arch = "wasm32", target_os = "unknown"))'.dev-dependencies]`, and document the requirement in `docs/platforms.md` and `rind-str0m/README.md`.
   - Add a `wasm-bindgen-test` case in `rind-str0m` exercising `default_provider().dtls_provider.generate_certificate()` on `wasm32-unknown-unknown` so a missing browser clock fails CI immediately.
2. **Gate `aws-lc-rs` dev-dependencies out of `target_family = "wasm"` and enable adapter WASM tests:**
   - Move `aws-lc-rs` in `rind-aws-lc-rs/Cargo.toml:117` to `[target.'cfg(not(any(miri, target_family = "wasm")))'.dev-dependencies]`, gate differential tests referencing `aws_lc_rs` under `#[cfg(not(target_family = "wasm"))]`, and add `rind-aws-lc-rs`'s non-differential tests (lib + vectors + key/AEAD/signature/KEM tests) to `sh/wasm.sh` and `sh/tasks/wasm.sh` on `wasm32-wasip2` (and `wasm32-unknown-unknown` with `wasm-bindgen-test` where no file I/O is used).
   - Move `aws-lc-rs` / `str0m-aws-lc-rs` / upstream `aws_lc_rs` dev-dependencies in `rind-dimpl`, `rind-jsonwebtoken`, `rind-object-store`, `rind-rcgen`, and `rind-str0m` behind `[target.'cfg(not(target_family = "wasm"))'.dev-dependencies]` (matching `rind-rustls/Cargo.toml:45`) and gate differential test files/functions on `#[cfg(not(target_family = "wasm"))]`, then run their non-differential tests in `sh/wasm.sh` and `sh/tasks/wasm.sh`.
   - Update `docs/platforms.md` to document `rind-aws-lc-rs` and adapter wasm test coverage.
3. **Validation:**
   - Run `just ci`, `just wasm`, and `CHECK_MODULES='wasm' just ci`.

## Related

- [kixel-ai/rind#2980](https://github.com/kixel-ai/rind/issues/2980) - tracks wasm32 target audit (`getrandom/wasm_js`) and Lean/Aeneas portable proof scope for AES-GCM/HKDF
- [Explicit additive alloc and wasm_js Cargo features](/quest/m4/api-cleanup/cargo-features-std-alloc-wasm.md) - adds opt-in `rind/wasm_js` and explicit `alloc` Cargo features on `rind`
