# [M] Defuse rind-fips/build.rs fat-LTO rebuilds in local dev and the merge queue

## Goal

Stop `rind-fips/build.rs` from compiling `rind` as an unoptimized build dependency and running unnecessary single-threaded fat-LTO release builds on non-FIPS edits in local development and `CHECK_QUEUE=1`, while keeping `#[cfg(rind_fips)]` compilation and full fat-LTO FIPS integrity and stack-scrubbing verification intact.

Non-goals: weakening the shipped FIPS module's release build flags (`opt-level=3`, `panic=abort`, `lto=fat`, `codegen-units=1`), altering the ELF integrity hash format, weakening `__break_tests` stack-scrubbing measurements, or removing `rind-fips` coverage from nightly and release checks.

## Plan

Settled 2026-12-10 (maintainer, `/quest-plan`): ✅ drop `rind` from `rind-fips` `[build-dependencies]` using a small pure-Rust HMAC-SHA256 in `build.rs`, narrow `rind-fips` test builds in `CHECK_QUEUE=1` to FIPS-touching diffs (with a fast compile check for other `rind` edits), and use non-fat-LTO `test-fast` only for plain dev/test builds while keeping fat-LTO for `--release`, `__break_tests`, integrity tests, and nightly/release checks (rejected: keeping fat-LTO everywhere; leaving `rind-fips` slow on every `rind` edit).

Measured baseline (2026-12-10):
- `rind-fips` `[build-dependencies] rind` builds all 672k LOC of `rind` at `opt=0` (~4.5s, 928 MiB RSS) solely to hash `librind_fips_module.so`.
- `rind-fips/build.rs` spawns a nested `cargo build --release` with `CARGO_PROFILE_RELEASE_LTO=fat` and `CODEGEN_UNITS=1`: **26.02s wall (23.64s CPU, 90% single-threaded), 857 MiB peak RSS, 0 `mbx` hits**. Because `sh/select.sh` adds `rind-fips` whenever `rind` or `Cargo.lock` changes, this runs on every `rind` PR in `CHECK_QUEUE=1` (despite `sh/dispatch.sh:576`'s comment) and up to 3 times (~78s) in local `just ci` (`rind-fips`, `--features __break_tests`, and `rind-acvp --features module`).

Implementation guidance:
1. **Remove `rind` from `rind-fips/Cargo.toml` `[build-dependencies]`:** implement a self-contained ~60-line pure-Rust SHA-256 + HMAC-SHA256 directly in `rind-fips/build.rs` (cross-checked against `rind`'s HMAC-SHA256 in `rind-fips` tests so it cannot drift).
2. **Keep `rerun-if-changed` sound across workspace splits:** keep watching `../Cargo.lock` AND emit `cargo::rerun-if-changed` dynamically for every path dependency of `rind-fips-module` (resolved from `cargo metadata` or workspace manifests so future extractions like `rind-low` never go stale). Because the nested build uses its own `--target-dir OUT_DIR/target`, Cargo already keeps unchanged units fresh across unrelated dev-dependency lockfile bumps without adding custom lockfile-digest state in `build.rs`.
3. **Preserve `#[cfg(rind_fips)]` coverage in `CHECK_QUEUE=1`:**
   - `#[cfg(rind_fips)]` blocks live not only in `rind/src/fips*`, but also in `lib.rs`, `low/mod.rs`, `low/{x86_64,aarch64}/cpu.rs`, `mid/{mldsa,mlkem,rng}.rs`, `high/{ecdsa,hmac_drbg}.rs`, and `high/signature/rsa.rs` (and `rind/build.rs` reads `CARGO_CFG_RIND_FIPS`).
   - Select the full `rind-fips` test suite in `CHECK_QUEUE=1` whenever the diff touches `rind-fips/`, `rind-acvp/`, `rind/build.rs`, `rind/src/fips*`, OR any changed `rind/src/` file mentioning `rind_fips` (checked dynamically via `grep -l rind_fips`).
   - For all other `rind/src/` edits in `CHECK_QUEUE=1`, skip building/running the `rind-fips` `.so` and tests, and instead run a cheap no-LTO `RUSTFLAGS='--cfg rind_fips --cfg rind_cpu_disable' cargo check -p rind-fips-module --locked --target-dir target/fips-module` backstop (reusing `sh/dispatch.sh:584`'s dedicated target dir so `RUSTFLAGS` never dirties the main `target/` directory). Nightly `check.yml` (`just ci --all`) and `release-checks.yml` continue running the full fat-LTO `rind-fips` and `rind-acvp` suites.
4. **Fast non-fat-LTO build for plain dev/test `rind-fips` only:** when built under Cargo's `test-fast`/dev profile WITHOUT `--release`, WITHOUT `CARGO_FEATURE___BREAK_TESTS`, WITHOUT integrity-only release verification (`RIND_FIPS_RELEASE_MODULE=1`), and outside nightly/release checks, compile `rind-fips-module` with `opt-level=1`, `lto=off`, `codegen-units=16` so plain `rind-fips` and `rind-acvp` test iteration builds in ~4-5s parallel. Keep `opt-level=3, lto=fat, codegen-units=1` unconditionally whenever `--release`, `CARGO_FEATURE___BREAK_TESTS` (whose stack-scrubbing sizes in `module/src/scrub.rs` apply to the shipped fat-LTO binary), or `RIND_FIPS_RELEASE_MODULE=1` (set by nightly `check.yml` and `release-checks.yml`) is active.
5. **Validation:** verify `rind-fips` integrity, fork, raw_fork, break, and `rind-acvp` tests pass in both plain dev and fat-LTO modes; verify a lockfile bump to a `rind-fips-module` dependency triggers a rebuild while an unrelated dev-dep lockfile edit leaves nested units fresh; verify `CHECK_QUEUE=1` selects `rind-fips` tests when editing `rind/src/mid/rng.rs` (which mentions `rind_fips`) and runs the `target/fips-module` `cargo check -p rind-fips-module` backstop on a non-`rind_fips` edit without dirtying the main `target/`; record before/after wall and CPU times in the PR body.

## Related

- [Adopt quest.toml task caching for local and merge-queue checks](/quest/m0/quest-task-cache.md) - keep `quest.toml` path inputs aligned with `rind-fips` gating
