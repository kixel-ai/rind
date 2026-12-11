# [M] Collapse 101 integration test binaries to ~18 and feature-gate ctgrind binaries

## Goal

Consolidate each workspace crate's multiple `tests/*.rs` integration test binaries into a single `tests/it/main.rs` binary (keeping 2-3 in `rind` only where feature/target boundaries require it) and gate all 15 `ctgrind.rs` integration test binaries behind `__ctgrind`, cutting ~83 separate `rustc` + linker invocations per workspace rebuild while keeping static `rlib` linking and full `cargo nextest` per-test parallelism.

Non-goals: changing any test assertions or test count, switching `test-fast` to dynamic linking (`dylib`), or removing any `admin/ctgrind` coverage.

## Plan

Settled 2026-12-10 (maintainer, `/quest-plan`): ✅ collapse 101 integration test binaries to ~18 (`tests/it/main.rs` per crate + feature-gate the 15 `ctgrind.rs` binaries behind `__ctgrind`) and keep static `rlib` linking (rejected: adding a `dylib` build mode for internal crates under `test-fast`).

Measured baseline (2026-12-10):
- Workspace currently compiles **101 separate integration test binaries** (`rind-fips`: 14, `rind`: 13, `rind-aws-lc-rs`: 10, `rind-ring`: 9, `rind-signature`: 8, `rind-rustls`: 7, `rind-rcgen`/`rind-aead`/`rind-openssl`: 5 each, etc.).
- Every integration test binary is an independent `rustc` + `lld` invocation linking `librind.rlib` (24 MiB), `libaws_lc_sys.rlib` (9.2 MiB), and dev-dependencies, bloating `target/` and `mbx` remote transfers.
- All **15 `ctgrind.rs` binaries** across adapters and `rind-fips` compile and link on every `just check` / `just ci` / merge-queue run even though `crabgrind` is a no-op outside `admin/ctgrind`.

Implementation guidance:
1. **Feature-gate all 15 `ctgrind.rs` binaries:** add `required-features` (e.g. `__ctgrind`, wiring adapter `__ctgrind` to `rind/__ctgrind` as `rind-fips` already does) on each `[[test]] name = "ctgrind"` entry and ensure `admin/ctgrind` passes `--features __ctgrind` when building them. Verify `admin/ctgrind` still discovers and runs every constant-time test.
2. **Consolidate integration test binaries per adapter and `rind-fips`:** move each crate's non-ctgrind `tests/*.rs` into `tests/it/main.rs` with `mod <name>;` submodules (preserving test names under module prefixes so `nextest` runs every test in parallel and `TESTING.md` / `admin/testing` updates cleanly). Keep separate binaries only where `Cargo.toml` needs different `required-features` or target `cfg`s (such as `rind-fips/tests/break.rs` under `__break_tests` or `rind-rustls` wasm-only vs non-wasm tests).
3. **Consolidate `rind/tests/*.rs` where compatible with `admin/test-scope`:** keep `rind`'s `crosschecks_*` split only to the extent it saves linking heavy oracle crates (which [extract-rind-tests-and-oracles](/quest/m0/dev-speed/extract-rind-tests-and-oracles.md) then moves into separate crates), and merge the non-crosscheck binaries (`aws_lc`, `cctv`, `cpu`, `debug`, `heap_scratch`, `spake2plus_entry`, `wycheproof`, `zeroing`) where feature/target requirements allow (preserving `wasm32-wasip2`'s `heap_scratch` + `cctv` targets and `sh/miri.sh`'s `cpu` + `debug` targets).
4. **Update inventories & docs:** update `admin/test-scope.toml`, `admin/testing`, `TESTING.md`, `sh/miri.sh`, `sh/wasm.sh`, `sh/dispatch.sh`, and `.config/nextest.toml` filter names so every test filter, Miri list, and `admin/testing` check matches the consolidated module paths.
5. **Validation:** verify identical test counts (`nextest list`), `just check`, `just ci`, `admin/test-scope check`, `admin/testing`, `admin/ctgrind` test listing, and record before/after integration-binary count, `target/test-fast` size, and workspace test rebuild wall/CPU time in the PR body.

## Related

- [Extract rind tests and heavy differential oracles into unpublished crates](/quest/m0/dev-speed/extract-rind-tests-and-oracles.md) - builds on the consolidated test structure
