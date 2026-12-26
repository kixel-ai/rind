# [M] Fix rind-str0m wasm32 clock panic and unblock adapter wasm32 tests and wide-arithmetic checks

## Goal

Fix the `wasm32-unknown-unknown` runtime panic in `rind-str0m`'s DTLS certificate generator (`time::OffsetDateTime::now_utc()` without `time/wasm-bindgen`), gate `aws-lc-rs` dev-dependencies out of `target_family = "wasm"` in `rind-aws-lc-rs` (and the remaining adapters that currently fail `cargo test --target wasm32-*`), and close the `wasm32` / `no_std` CI matrix gaps (`wasm32-wasip1`, `wasm32v1-none`, `wasm32` with `-C target-feature=+wide-arithmetic`, and `--no-default-features` on `no_std` for `rind` and `rind-aws-lc-rs`).

Non-goals: adding `rind/wasm_js` or explicit `std`/`alloc` Cargo features to `rind` (tracked in `/quest/m4/api-cleanup/cargo-features-std-alloc-wasm.md`), building C `aws-lc-sys` for WebAssembly, or changing the Lean/Aeneas portable proof scope for AES-GCM/HKDF mentioned in [kixel-ai/rind#2980](https://github.com/kixel-ai/rind/issues/2980).

## Plan

Root causes:
1. `rind-str0m/Cargo.toml:28` depends on `time = { version = "0.3", default-features = false, features = ["std"] }` without `wasm-bindgen`, and `rind-str0m/src/dtls.rs:93` calls `OffsetDateTime::now_utc()`. On `wasm32-unknown-unknown`, `time` without `wasm-bindgen` calls `std::time::SystemTime::now()`, which panics at runtime (`time not implemented on this platform`). `admin/wasm-fixture/Cargo.toml` omits `time/wasm-bindgen`, and `sh/wasm.sh` / `sh/tasks/wasm.sh` only run `cargo clippy --lib` on `rind-str0m` rather than executing its tests on `wasm32-unknown-unknown`.
2. `rind-aws-lc-rs/Cargo.toml:117` puts `aws-lc-rs` under `[target.'cfg(not(miri))'.dev-dependencies]` instead of `[target.'cfg(not(any(miri, target_family = "wasm")))'.dev-dependencies]` (unlike `rind/Cargo.toml:89`, `rind-ring/Cargo.toml:73`, `rind-rustls/Cargo.toml:45`, and `rind-tests`), breaking `cargo test` and `cargo clippy --tests` on `wasm32-wasip2` and `wasm32-unknown-unknown`. `rind-dimpl`, `rind-jsonwebtoken`, `rind-object-store`, `rind-rcgen`, and `rind-str0m` likewise list `aws-lc-rs` (or upstream `aws_lc_rs` features) unconditionally in `[dev-dependencies]`, preventing any of their non-differential tests from compiling or running on WebAssembly.
3. Several supported `wasm32` and `no_std` configurations have zero CI coverage:
   - `wasm32-wasip2` with `-C target-feature=+wide-arithmetic` (the only target combining `target_pointer_width = "32"` with `rind_limb = "64"`, implemented in `rind/build.rs:116-119` and documented in `docs/platforms.md:162`),
   - `wasm32-wasip1` (`getrandom 0.4` WASI preview 1 backend) and `wasm32v1-none` (`no_std` WASM with `--cfg getrandom_backend="custom"`),
   - `rind --no-default-features` and `rind-aws-lc-rs --no-default-features` on `x86_64-unknown-none` (`sh/tasks/nostd.sh:12-22` only tests `rind-aws-lc-rs` with default features or with `ring-io,ring-sig-verify`, and `sh/powerset.sh` runs only on `x86_64-unknown-linux-gnu`).

Implementation steps:
1. **Fix `rind-str0m` browser clock per `## Waiting`**:
   - Apply the chosen `time/wasm-bindgen` wiring (in `admin/wasm-fixture/Cargo.toml` + `rind-str0m` `wasm32-unknown-unknown` dev-dependencies + docs, or directly in `rind-str0m/Cargo.toml`).
   - Add a `wasm-bindgen-test` case in `rind-str0m` exercising `default_provider().dtls_provider.generate_certificate()` on `wasm32-unknown-unknown` so a missing browser clock fails CI immediately.
2. **Gate `aws-lc-rs` dev-dependencies out of `target_family = "wasm"` and enable adapter WASM tests**:
   - Move `aws-lc-rs` in `rind-aws-lc-rs/Cargo.toml:117` to `[target.'cfg(not(any(miri, target_family = "wasm")))'.dev-dependencies]`, gate differential tests referencing `aws_lc_rs` under `#[cfg(not(target_family = "wasm"))]`, and add `rind-aws-lc-rs`'s non-differential tests (lib + vectors + key/AEAD/signature/KEM tests) to `sh/wasm.sh` and `sh/tasks/wasm.sh` on `wasm32-wasip2` (and `wasm32-unknown-unknown` with `wasm-bindgen-test` where no file I/O is used).
   - Move `aws-lc-rs` / `str0m-aws-lc-rs` / upstream `aws_lc_rs` dev-dependencies in `rind-dimpl`, `rind-jsonwebtoken`, `rind-object-store`, `rind-rcgen`, and `rind-str0m` behind `[target.'cfg(not(target_family = "wasm"))'.dev-dependencies]` (matching `rind-rustls/Cargo.toml:45`) and gate differential test files/functions on `#[cfg(not(target_family = "wasm"))]`, then run their non-differential tests in `sh/wasm.sh` and `sh/tasks/wasm.sh`.
3. **Close `wasm32` and `no_std` feature-matrix CI gaps**:
   - Extend `sh/tasks/nostd.sh` to also check `rind --no-default-features` and `rind-aws-lc-rs --no-default-features` on `x86_64-unknown-none`.
   - Extend `sh/tasks/cross.sh` to check `wasm32-wasip1` and `wasm32v1-none` (with `--cfg getrandom_backend="custom"`), and add a `wasm32-wasip2` check/test with `-C target-feature=+wide-arithmetic` (exercising `target_pointer_width = "32"` + `rind_limb = "64"`) once the CI toolchain is Rust >= 1.101 or in the nightly job.
   - Update `docs/platforms.md` to document `rind-str0m`'s browser clock requirement (`time/wasm-bindgen`), `wasm32-wasip1` / `wasm32v1-none`, and `rind-aws-lc-rs`'s wasm test coverage.
4. **Validation**:
   - Run `just ci`, `just wasm`, `just powerset`, and `CHECK_MODULES='cross nostd wasm' just ci`.

## Waiting

- Maintainer: How should `rind-str0m` wire `time`'s browser clock (`time/wasm-bindgen`) on `wasm32-unknown-unknown`?
  - Keep `time/wasm-bindgen` caller-supplied (matching `getrandom/wasm_js` and `rustls-pki-types/web`): add it to `admin/wasm-fixture/Cargo.toml` and `rind-str0m`'s `wasm32-unknown-unknown` dev-dependencies, and document it in `docs/platforms.md` and `rind-str0m/README.md` (Recommended) - avoids forcing `wasm-bindgen`/`js-sys` onto non-JS `wasm32-unknown-unknown` hosts while proving `generate_certificate()` works in browser CI
  - Enable `time/wasm-bindgen` directly in `rind-str0m/Cargo.toml` under `[target.'cfg(all(target_arch = "wasm32", target_os = "unknown"))'.dependencies]` - makes `generate_certificate()` work out of the box in browsers without caller `Cargo.toml` additions, at the cost of coupling all `wasm32-unknown-unknown` builds of `rind-str0m` to `wasm-bindgen`

## Related

- [kixel-ai/rind#2980](https://github.com/kixel-ai/rind/issues/2980) - tracks wasm32 target audit (`getrandom/wasm_js`) and Lean/Aeneas portable proof scope for AES-GCM/HKDF
- [Explicit additive std, alloc, and wasm_js Cargo features](/quest/m4/api-cleanup/cargo-features-std-alloc-wasm.md) - adds opt-in `rind/wasm_js` and explicit `std`/`alloc` Cargo features on `rind`
