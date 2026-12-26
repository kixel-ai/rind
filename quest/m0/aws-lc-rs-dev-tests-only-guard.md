# [S] Enforce dev-tests-only release guard and AWS_LC_RS_DEV_TESTS_ONLY parity in rind-aws-lc-rs

## Goal

`rind-aws-lc-rs` refuses `dev-tests-only` outside development profiles and handles the `AWS_LC_RS_DEV_TESTS_ONLY` environment variable consistently with upstream `aws-lc-rs`, closing both the missing release guard for direct `rind-aws-lc-rs` dependents and the `AWS_LC_RS_DEV_TESTS_ONLY=0` release-guard bypass / `AWS_LC_RS_DEV_TESTS_ONLY=1` compilation failure in `kixel-ai/rind-patch`.

Non-goals: adding `rand::unsealed` or `agreement::*::generate_for_test` (intentionally omitted in `rind-aws-lc-rs/README.md` because rind draws its own randomness).

## Plan

Root cause: `rind-aws-lc-rs` has no `build.rs` and gates `SecureRandom::mut_fill` (`rind-aws-lc-rs/src/rand.rs:14,23`) directly on `#[cfg(feature = "dev-tests-only")]`. Upstream `aws-lc-rs-1.20.0/build.rs:26-49` resolves `AWS_LC_RS_DEV_TESTS_ONLY` (overriding the Cargo feature in either direction), panics when enabled on any non-`dev`/`debug`/`test` profile, and emits `cargo:rustc-cfg=dev_tests_only` to gate `SecureRandom::mut_fill` (`aws-lc-rs-1.20.0/src/rand.rs:64,77`). As a result:
- Direct `rind-aws-lc-rs` consumers with `features = ["dev-tests-only"]` silently compile `mut_fill` into `--release` builds.
- `AWS_LC_RS_DEV_TESTS_ONLY=1 cargo test` fails to expose `SecureRandom::mut_fill`.
- In `kixel-ai/rind-patch`, `AWS_LC_RS_DEV_TESTS_ONLY=0 cargo build --release --features dev-tests-only` bypasses the shim's release panic while Cargo still forwards `rind-aws-lc-rs/dev-tests-only`, silently exposing `mut_fill` in release builds.

Implementation steps:
1. Apply the `## Waiting` decision:
   - If adding a minimal `build.rs` (Recommended): add `rind-aws-lc-rs/build.rs` mirroring `aws-lc-rs-1.20.0/build.rs:26-49` (with `cargo:rustc-check-cfg=cfg(dev_tests_only)` and `cargo:rerun-if-env-changed=AWS_LC_RS_DEV_TESTS_ONLY`), switch `rind-aws-lc-rs/src/rand.rs:14,23` from `#[cfg(feature = "dev-tests-only")]` to `#[cfg(dev_tests_only)]`, add `rind-*/build.rs` to `quest.toml`'s `adapters`, `nostd`, and `wasm` path lists so `build.rs` edits trigger those tasks, and note on `kixel-ai/rind-patch#17` that `aws-lc-rs/build.rs` in `rind-patch` can be removed once released.
   - If keeping `rind-aws-lc-rs` build-script-free: add a `#[cfg(all(feature = "dev-tests-only", not(debug_assertions)))] compile_error!(...)` guard in `rind-aws-lc-rs/src/lib.rs`, document in `rind-aws-lc-rs/README.md` that `AWS_LC_RS_DEV_TESTS_ONLY` is unsupported, and update `kixel-ai/rind-patch#17` to stop skipping its release panic on `AWS_LC_RS_DEV_TESTS_ONLY=0`.
2. Add tests verifying all four combinations: `dev-tests-only` in dev builds (exposes `mut_fill`), `dev-tests-only` in release builds (rejected), `AWS_LC_RS_DEV_TESTS_ONLY=1` in dev builds, and `AWS_LC_RS_DEV_TESTS_ONLY=0` with `--features dev-tests-only` in release builds (per the chosen option).
3. Verify with `just ci` and `admin/adapter-api`.

## Waiting

- Maintainer: Should `rind-aws-lc-rs` add a minimal `build.rs` for `dev-tests-only` / `AWS_LC_RS_DEV_TESTS_ONLY` parity?
  - Add a minimal zero-dependency `build.rs` emitting `cfg(dev_tests_only)` (Recommended) - provides full `aws-lc-rs` parity (supporting `AWS_LC_RS_DEV_TESTS_ONLY=1` in tests and `=0` in release without exposing `mut_fill`) and lets `kixel-ai/rind-patch` delete its own `aws-lc-rs/build.rs`
  - Keep `rind-aws-lc-rs` build-script-free with a `#[cfg(all(feature = "dev-tests-only", not(debug_assertions)))] compile_error!` guard - avoids adding a build script to `rind-aws-lc-rs`, at the cost of not supporting `AWS_LC_RS_DEV_TESTS_ONLY=0/1` and checking `debug_assertions` instead of Cargo `PROFILE`

## Related

- [kixel-ai/rind-patch#17](https://github.com/kixel-ai/rind-patch/issues/17) - tracks the corresponding shim release-guard bypass and env-var mismatch in `rind-patch`
