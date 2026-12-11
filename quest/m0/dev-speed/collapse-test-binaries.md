# [M] Collapse 101 integration test binaries to ~25-30 and feature-gate adapter ctgrind binaries

## Goal

Consolidate each workspace crate's compatible `tests/*.rs` integration test binaries into a single `tests/it/main.rs` binary (keeping separate binaries only where `#[global_allocator]`, `required-features`, or target `cfg`s require isolation) and gate the 14 adapter `ctgrind.rs` integration test binaries behind an empty `__ctgrind` feature (keeping `rind-fips/tests/ctgrind.rs` in the default build since `rind-fips/__ctgrind` invokes `libclang`), cutting ~70+ separate `rustc` + linker invocations per workspace rebuild while keeping static `rlib` linking and full `cargo nextest` per-test parallelism.

Non-goals: changing any test assertions or losing lint/compile coverage of `ctgrind.rs` targets, switching `test-fast` to dynamic linking (`dylib`), merging binaries that define distinct `#[global_allocator]` instances, or removing any `admin/ctgrind` coverage.

## Plan

Settled 2026-12-10 (maintainer, `/quest-plan`): ✅ collapse integration test binaries (`tests/it/main.rs` per crate + feature-gate the 15 `ctgrind.rs` binaries behind `__ctgrind`) and keep static `rlib` linking (rejected: adding a `dylib` build mode for internal crates under `test-fast`).

Measured baseline (2026-12-10):
- Workspace currently compiles **101 separate integration test binaries** (`rind-fips`: 14, `rind`: 13, `rind-aws-lc-rs`: 10, `rind-ring`: 9, `rind-signature`: 8, `rind-rustls`: 7, `rind-rcgen`/`rind-aead`/`rind-openssl`: 5 each, etc.).
- Every integration test binary is an independent `rustc` + `lld` invocation linking `librind.rlib` (24 MiB), `libaws_lc_sys.rlib` (9.2 MiB), and dev-dependencies, bloating `target/` and `mbx` remote transfers.
- All **15 `ctgrind.rs` binaries** across adapters and `rind-fips` compile and link on every `just check` / `just ci` / merge-queue run even though `crabgrind` is a no-op outside `admin/ctgrind`.

Implementation guidance:
1. **Feature-gate the 14 adapter `ctgrind.rs` binaries with an empty `__ctgrind = []` feature and preserve their compile/lint guard:** keep each adapter's `__ctgrind = []` feature empty (never wire adapter `__ctgrind` to `rind/__ctgrind`, which would break `--all-features` builds in `check:nostd` and `docs.rs` by pulling in `crabgrind`/libclang). Add `required-features = ["__ctgrind"]` to each adapter's `[[test]] name = "ctgrind"` entry, update `admin/ctgrind` to pass the adapter's `--features __ctgrind` together with `rind/__ctgrind`, and add a fast `cargo clippy --tests --features <adapter>/__ctgrind` (or `cargo nextest run --test ctgrind --features __ctgrind`) check in extended `just ci` (for changed adapters) and nightly `just ci --all` so API renames or broken asserts in `ctgrind.rs` (such as `rind-openssl/tests/ctgrind.rs`) are caught immediately without waiting for weekly `ctgrind.yml` and without requiring `libclang`. Keep `rind-fips/tests/ctgrind.rs` in the default build without `required-features = ["__ctgrind"]`, because `rind-fips/build.rs:105,139` enables `rind/__ctgrind` (`libclang`) whenever `rind-fips/__ctgrind` is set, so its existing feature must stay reserved for Valgrind runs under `admin/ctgrind`.
2. **Consolidate compatible integration test binaries per adapter and `rind-fips`:** move each crate's non-ctgrind `tests/*.rs` into `tests/it/main.rs` with `mod <name>;` submodules, keeping a binary separate whenever it:
   - defines a `#[global_allocator]` (such as `rind-rustls/tests/allocations.rs`, `rind-rustls/tests/hkdf.rs`, `rind/tests/heap_scratch.rs`, `rind/tests/zeroing.rs`, and any adapter `zeroing.rs` with a custom allocator), so allocators never conflict or silently wrap unrelated tests;
   - requires distinct `required-features` (such as `rind-fips/tests/break.rs` under `__break_tests`); or
   - targets a distinct platform subset (such as `wasm32` vs non-wasm differential tests).
3. **Consolidate `rind/tests/*.rs` where compatible:** keep `heap_scratch.rs` and `zeroing.rs` separate (each owns a `#[global_allocator]`), keep `rind`'s `crosschecks_*` binaries separate until [extract-rind-tests-and-oracles](/quest/m0/dev-speed/extract-rind-tests-and-oracles.md) relocates them, and consolidate compatible non-allocator binaries (`aws_lc`, `cctv`, `cpu`, `debug`, `spake2plus_entry`, `wycheproof`) only where `wasm32-wasip2` (`cctv`) and `sh/miri.sh` (`cpu`, `debug`) target filters remain clean.
4. **Update every `--test <name>` caller, inventory, and doc:** grep the entire repository for `--test ` and update every caller (including `admin/test-scope.toml`, `admin/testing`, `TESTING.md`, `AUDIT-SCOPE.md`, `sh/miri.sh`, `sh/wasm.sh`, `sh/portable.sh`, `sh/dispatch.sh`, `.github/workflows/openssl-libraries.yml`, and `.config/nextest.toml`) so every test filter, scheduled workflow, Miri list, and `admin/testing` check matches the consolidated module paths.
5. **Validation:** verify identical non-ctgrind test counts on default `nextest list` runs and identical `ctgrind.rs` test counts under `--features __ctgrind`; verify `just check`, `just ci`, `CHECK_MODULES=nostd just ci --all` (confirming `--all-features` never invokes `crabgrind`), `admin/test-scope check`, `admin/testing`, and `admin/ctgrind` test listing; record before/after integration-binary count, `target/test-fast` size, and workspace test rebuild wall/CPU time in the PR body.

## Related

- [Extract rind tests and heavy differential oracles into unpublished crates](/quest/m0/dev-speed/extract-rind-tests-and-oracles.md) - builds on the consolidated test structure
