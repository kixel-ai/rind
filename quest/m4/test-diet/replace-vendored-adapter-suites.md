# [L] Replace vendored upstream aws-lc-rs and ring test suites with differential API-parity suites

## Goal

Replace the frozen vendored upstream test suites `rind-aws-lc-rs/tests/aws-lc-rs/` (25,776 LoC) and `rind-ring/tests/ring/` (12,640 LoC) plus duplicate `rind-{aws-lc-rs,ring}/tests/it/wycheproof.rs` (166 LoC) with concise differential API-parity suites in `rind-aws-lc-rs/tests/it/` and `rind-ring/tests/it/` (~3,000 LoC total) tested directly against real `aws-lc-rs` and `ring` dev-dependencies — plus a dedicated browser-wasm (`wasm32-unknown-unknown`) test target for `rind-ring` — cutting ~35,000 LoC (~25% of total test footprint) and speeding up every workspace build/test across all platforms.

Non-goals: weakening adapter API compatibility with upstream `aws-lc-rs` or `ring` (`.claude/rules/adapters.md`); dropping `rind-ring`'s browser-wasm (`wasm32-unknown-unknown`) JS-RNG coverage in `sh/wasm.sh`; reducing primitive crypto vector/differential coverage in `rind-tests`.

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan` test/CI audit): ✅ replace vendored upstream suites with focused differential API-parity suites in `tests/it/` (~-35k LoC) (rejected: conservative trim keeping upstream Rust files; keeping vendored suites as-is). Testing differentially against the live `aws-lc-rs` and `ring` dev-dependencies tracks upstream behavior automatically on bumps and avoids re-running 38k lines of primitive crypto KATs already covered by `rind-tests` and Lean proofs.

Implementation scope:

1. **Migrate shared files read outside the adapters first**:
   - `admin/spec-tests/src/cases.rs:2681` and `admin/spec-tests/src/test.rs:41` read `rind-ring/tests/ring/rsa_pss_sign_tests.txt` — move it to `thirdparty/vectors/` and update both paths.
   - `sh/fuzz-seed.sh:19` (`ring=rind-ring/tests/ring`) pulls seed inputs from `rind-ring/tests/ring` — move any seed files it consumes into `fuzz/seeds/` (or `thirdparty/vectors/`) and update `sh/fuzz-seed.sh`.
2. **Preserve `rind-ring`'s `wasm32-unknown-unknown` browser test target**:
   - `sh/wasm.sh:35` runs `cargo nextest run -p rind-ring --test ring --features wasm32_unknown_unknown_js --locked --release --target wasm32-unknown-unknown`, which today relies on `wasm_bindgen_test` inside the vendored `ring` target.
   - Keep the `wasm-bindgen-test` dev-dependency in `rind-ring/Cargo.toml`, add a compact `rind-ring/tests/wasm.rs` target with compiled-in vectors exercising `SystemRandom` (JS randomness), AEAD, digest, HMAC, HKDF, PBKDF2, agreement, and signature on `wasm32-unknown-unknown`, and update `sh/wasm.sh:35` from `--test ring` to `--test wasm`.
3. **Audit unique API/edge-case assertions before deletion**:
   - Scan `rind-aws-lc-rs/tests/aws-lc-rs/` and `rind-ring/tests/ring/` for non-primitive API edge cases not yet covered by `rind-{aws-lc-rs,ring}/tests/it/` (key parsing/encoding formats, trait impls `Send`/`Sync`/`Clone`/`PartialEq`, error-on-wrong-length/nonce/key-size, PKCS#8 v1/v2 & SPKI handling, RSA key-size bounds, `SystemRandom`, `KeyPair` cloning, streaming `Context` cloning/update edge cases, HKDF/PBKDF2/HMAC/AEAD/agreement/signature/cipher/KEM API quirks).
   - Express each unique behavior as a concise differential test comparing `rind_aws_lc_rs` vs `aws_lc_rs` (and `rind_ring` vs `ring`) in `tests/it/`.
4. **Delete vendored snapshots & duplicate Wycheproof runners**:
   - Delete `rind-aws-lc-rs/tests/aws-lc-rs/`, `rind-ring/tests/ring/`, `rind-aws-lc-rs/tests/it/wycheproof.rs`, and `rind-ring/tests/it/wycheproof.rs`, along with their Cargo test harness entries and any now-unused dev-dependencies.
5. Verify with `just ci`, `just wasm` (confirming both `wasm32-wasip2` and `wasm32-unknown-unknown` pass for `rind-ring`), and `admin/spec-tests`.

## Required

- [Replace TESTING.md mirror and admin/testing with a focused VG trace check](/quest/m0/ci-diet/drop-testing-mirror.md) - avoids `TESTING.md` churn when deleting adapter test files

## Related

- [Group workspace crates by role](/quest/m4/repo-layout/group-workspace-crates.md) - references `rind-ring/tests/ring/rsa_pss_sign_tests.txt`
- [Delete redundant primitive unit tests and brittle Debug/prose assertions](/quest/m4/test-diet/trim-redundant-and-brittle-tests.md) - removes `debug_eq!` from `rind-aws-lc-rs/tests/it/accessors.rs` and `rind-ring/tests/it/surfaces.rs`
