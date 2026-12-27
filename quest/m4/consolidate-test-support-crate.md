# [S] Consolidate cross-crate #[path] test harnesses and copy-pasted vector loaders into rind-test-support

## Goal

Eliminate cross-crate `#[path]` test hacks for `freed`, `vectors`, `file_test`, and `shard`, retire the eight adapter `unit_inputs` overrides in `quest.toml`, consolidate copy-pasted `ruzstd`/Wycheproof vector loaders across the workspace into one build-script-free unpublished crate `rind-test-support` (zero `rind` dependency), and remove the one-line `rind-bench/benches/common/mod.rs` re-export stub.

Non-goals: publishing `rind-test-support` to crates.io, moving `rind-tests/tests/oracle/` into `rind-test-support` (the oracle is shared only by `fuzz` and `rind-tests`, so its `#[path]` includes, `rind-fuzz`'s `unit_inputs`, and `admin/test-scope.toml`'s `oracle/` entry stay as-is, keeping `rind-test-support` build-script-free and free of crypto oracle dependencies), adding `[lib]` targets to `rind-bench` or `rind-bench-boring` (which would pull `boring-sys`/`openssl-sys` into workspace `--lib`/`--tests` builds like `admin/ctgrind`, `rs-extended`, ASan, and `rs` where `cmake`/OpenSSL are absent, while `rind-bench-boring/benches/support/`'s `macro_rules!` files still expand per bench), modifying `fuzz/build.rs` (already a symlink to `../rind/build.rs`), or duplicating the vendored test-suite removals in [replace-vendored-adapter-suites](/quest/m0/test-diet/replace-vendored-adapter-suites.md) and [trim-redundant-and-brittle-tests](/quest/m0/test-diet/trim-redundant-and-brittle-tests.md).

## Plan

Decided 2026-12-26 (structural simplification audit): ✅ create a minimal, build-script-free unpublished `rind-test-support` crate (`role = "internal"`, `publish = false`, zero dependency on `rind`, containing only `freed`, `vectors`, and `shard`), drop the `rind-bench/benches/common/mod.rs` re-export stub without adding bench `[lib]` targets, and leave `rind-tests/tests/oracle/`'s `#[path]` includes between `fuzz` and `rind-tests` alone (rejected: adding `src/lib.rs` to `rind-tests`, which creates a `rind` <-> `rind-tests` dev-dependency cycle or leaks `ml-dsa`/`slh-dsa` defaults into adapter `--no-default-features` / `sh/powerset.sh` runs; adding an `oracle` feature + second `#[path = "../rind/build.rs"]` build script on `rind-test-support`; adding `[lib]` targets to `rind-bench`/`rind-bench-boring`, which breaks `ctgrind` and ASan).

1. **Introduce build-script-free `rind-test-support` (`role = "internal"`, `publish = false`):**
   - Add `rind-test-support` to workspace `members` in root `Cargo.toml` (already matched by `rind*/**` in `[tests.rs]` / `[tests.rs-extended]` and classified as `internal` by `sh/crates.sh`).
   - Register the new internal crate in audit/supply-chain metadata:
     - Add `"rind-test-support/"` to `TOOLING` in `admin/audit` so `freed`'s `unsafe impl GlobalAlloc` stays exempt from the shipped-code `UNSAFE` table.
     - Add `[policy.rind-test-support]` (`criteria = []`, `dev-criteria = []`) to `supply-chain/config.toml` matching `rind-tests` and `rind-fuzz`.
   - Move shared, `rind`-independent test infrastructure into `rind-test-support/src/` (no `build.rs`, no optional features):
     - `freed` (`#[cfg(not(target_os = "none"))]`): allocation/zeroing recorder from `rind-tests/tests/freed/mod.rs` (pure `std`, zero extra crates).
     - `vectors` (`#[cfg(not(target_os = "none"))]`, with `ruzstd`, `serde`, `serde_json`, `hex` under `[target.'cfg(not(target_os = "none"))'.dependencies]` so bare-metal `thumbv6m` builds stay `no_std`): unified `open_zst`, uncompressed-fallback `read_vector_bytes` (preserving `admin/spec-tests/src/cases.rs`'s fallback for plain files such as `rind-ring/tests/ring/rsa_pss_sign_tests.txt`), Wycheproof (`ExpectedResult`, group/test loaders), ACVP, CCTV, `file_test`, and `der()` helpers resolving the shared workspace root from `Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().join("thirdparty")` so each loader appends its own subdirectory (`vectors/`, `acvp/`, `cavp-sha1/`) and crates at any directory depth work identically. Consolidate the duplicated `ruzstd::decoding::StreamingDecoder` code currently repeated across `rind/src/test/{vectors,file_test}.rs`, `rind-tests/tests/it/{wycheproof,cctv}.rs`, `rind-tests/tests/crosschecks_rsa.rs`, `rind-dimpl/tests/it/provider.rs`, `rind-aws-lc-rs/tests/it/{wycheproof,ec_public_keys}.rs`, `rind-ring/tests/it/wycheproof.rs`, and `admin/spec-tests/src/cases.rs`.
     - `shard`: test sharding helper from `rind/src/test/shard.rs`.
2. **Retire cross-crate `#[path]` includes and update `quest.toml` & `admin/test-scope`:**
   - Replace `#[path = "../../rind-tests/tests/freed/mod.rs"]` in `rind-aws-lc-rs`, `rind-dimpl`, `rind-jsonwebtoken`, `rind-object-store`, `rind-rcgen`, `rind-ring`, `rind-rustls`, and `rind-str0m` (`zeroing.rs` and `hkdf.rs`) with path-only `[dev-dependencies]` `rind-test-support = { path = "../rind-test-support" }` (stripped cleanly by `cargo package`, matching `rind-rcgen`'s existing `rind-rustls` dev-dep).
   - Replace `#[path = "../../../rind/src/test/{vectors,file_test,shard}.rs"]` in `rind-tests` (plus `admin/spec-tests`'s zstd loader and `rind`'s own vector helpers) with `rind-test-support`. Keep `fuzz/fuzzer/oracle.rs`'s `#[path = "../../rind-tests/tests/oracle/*.rs"]` includes intact.
   - Delete the now-redundant eight adapter entries listed above from both `[tests.rs.unit_inputs]` and `[tests.rs-extended.unit_inputs]` in `quest.toml` (keeping `rind-fuzz` and `rind-loom`), letting Cargo metadata track `rind-test-support` natively.
   - Add `"rind-test-support/"` to `[tests.cross]` `paths`, `[tests.abi-check-extended]` `inputs`, `[tests.structure-source]` `paths`, and `[tests.scope]` `paths` in `quest.toml`.
   - Remove `"rind-tests/tests/freed/"` from `full` in `admin/test-scope.toml` (keeping `"rind-tests/tests/oracle/"`, and without adding `"rind-test-support/"` to `full`, which `check_files_command` only checks against `rind/src/` and `rind-tests/tests/`), and update `scope()` in `admin/test-scope` so any changed path under `rind-test-support/` triggers a full test run.
3. **Delete the `rind-bench/benches/common/mod.rs` re-export stub:**
   - Delete the one-line `rind-bench/benches/common/mod.rs` (`pub use rind_bench_common::*;`) and import `rind_bench_common` directly in `rind-bench/benches/*.rs` (no new `[lib]` target).
4. **Verify:**
   - Run `just ci`, `admin/audit check`, `cargo vet`, `admin/test-scope check-files`, `sh/test-dispatch.sh`, `sh/crates.sh`, `sh/powerset.sh`, `cargo package --no-verify` on every published crate (`rind` and all adapters) to confirm path-only `rind-test-support` dev-deps package cleanly, and `cargo check --benches -p rind-bench`.

## Related

- [Replace vendored upstream aws-lc-rs and ring test suites with differential API-parity suites](/quest/m0/test-diet/replace-vendored-adapter-suites.md) - retires duplicated adapter Wycheproof suites directly; coordinate so deleted files need not migrate twice
- [Trim redundant CAVP, Debug, and brittle test cases across rind and adapters](/quest/m0/test-diet/trim-redundant-and-brittle-tests.md) - complementary test-suite simplification
