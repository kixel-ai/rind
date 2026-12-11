# [M] Defuse rind-fips/build.rs fat-LTO rebuilds in local dev and the merge queue

## Goal

Stop `rind-fips/build.rs` from compiling `rind` as an unoptimized build dependency and running single-threaded fat-LTO release builds on every `rind` or `Cargo.lock` edit in local development and `CHECK_QUEUE=1`, cutting merge-queue compile time by ~30s and local `just ci` by ~65-78s while preserving full fat-LTO FIPS integrity verification in `--release`, nightly `check.yml`, and release checks.

Non-goals: weakening the shipped FIPS module's release build flags (`opt-level=3`, `panic=abort`, `lto=fat`, `codegen-units=1`), altering the ELF integrity hash format, or removing `rind-fips` coverage from nightly and release checks.

## Plan

Settled 2026-12-10 (maintainer, `/quest-plan`): ✅ drop `rind` from `rind-fips` `[build-dependencies]` using a small pure-Rust HMAC-SHA256 in `build.rs`, exclude `rind-fips` from `CHECK_QUEUE=1` unless `rind-fips/`, `rind-acvp/`, or `rind/src/fips*` changed, and build `rind-fips-module` under a non-fat-LTO `test-fast` profile in dev/test builds while keeping fat-LTO for `--release`, integrity tests, and nightly/release checks (rejected: keeping `rind-fips` in `CHECK_QUEUE=1` on every `rind` edit; keeping fat-LTO in dev/test builds).

Measured baseline (2026-12-10):
- `rind-fips` `[build-dependencies] rind` builds all 672k LOC of `rind` at `opt=0` (~4.5s, 928 MiB RSS) solely to hash `librind_fips_module.so`.
- `rind-fips/build.rs` spawns a nested `cargo build --release` with `CARGO_PROFILE_RELEASE_LTO=fat` and `CODEGEN_UNITS=1`: **26.02s wall (23.64s CPU, 90% single-threaded), 857 MiB peak RSS, 0 `mbx` hits**. Because `sh/select.sh` adds `rind-fips` whenever `rind` or `Cargo.lock` changes, this runs on every `rind` PR in `CHECK_QUEUE=1` (despite `sh/dispatch.sh:576`'s comment) and up to 3 times (~78s) in local `just ci` (`rind-fips`, `--features __break_tests`, and `rind-acvp --features module`).

Implementation guidance:
1. **Remove `rind` from `rind-fips/Cargo.toml` `[build-dependencies]`:** implement a self-contained ~60-line pure-Rust SHA-256 + HMAC-SHA256 directly in `rind-fips/build.rs` (tested against `rind`'s HMAC-SHA256 in `rind-fips` tests so it cannot drift).
2. **Narrow `rerun-if-changed` in `rind-fips/build.rs`:** stop watching root `../Cargo.lock` (workspace dev-dependency bumps do not affect `rind-fips-module`, which depends only on `rind`, `cfg-if`, and `getrandom`); watch `module/Cargo.toml`, `../rind/Cargo.toml`, `../rind/build.rs`, `../rind/src`, `module`, and `build.rs` (or hash only `rind-fips-module`'s resolved dependency versions).
3. **Skip `rind-fips` in `CHECK_QUEUE=1` and `just check` on non-FIPS diffs:** in `sh/select.sh` (or `sh/dispatch.sh`), omit `rind-fips` and `rind-acvp` from the `CHECK_QUEUE=1` and `just check` package list unless the diff touches `rind-fips/`, `rind-acvp/`, `rind/src/fips*`, or `--all` is set. Nightly `check.yml` (`just ci --all`) and `release-checks.yml` continue testing `rind-fips` and `rind-acvp` on every `rind` change.
4. **Fast non-fat-LTO dev/test build for `rind-fips-module`:** add an opt-in fast build mode (e.g., when built under Cargo's `test-fast`/dev profile without `--release` and without `RIND_FIPS_RELEASE_MODULE=1` or an integrity-only feature) that compiles `rind-fips-module` with `opt-level=1`, `lto=off`, `codegen-units=16` so local `just ci` and `rind-fips` iteration run in ~4-5s parallel and share `mbx` cache cleanly. Keep `opt-level=3, lto=fat, codegen-units=1` unconditionally for `--release`, `tests/integrity.rs` (or `RIND_FIPS_RELEASE_MODULE=1` in nightly `check.yml` / `release-checks.yml`), and production builds.
5. **Validation:** verify `rind-fips` integrity, fork, raw_fork, break, and `rind-acvp` tests pass in both fast-dev and fat-LTO release modes; verify `sh/dispatch.sh ci --query` / `sh/select.sh` excludes `rind-fips` under `CHECK_QUEUE=1` on a non-FIPS `rind/src/` edit and includes it on a `rind-fips/` or `rind/src/fips.rs` edit; record before/after wall and CPU times in the PR body.

## Related

- [Adopt quest.toml task caching for local and merge-queue checks](/quest/m0/quest-task-cache.md) - keep `quest.toml` path inputs aligned with `rind-fips` gating
