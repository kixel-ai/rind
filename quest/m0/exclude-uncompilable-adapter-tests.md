# [S] Exclude uncompilable tests from published adapters and gate in admin/audit

## Goal

Fix [#3235](https://github.com/kixel-ai/rind/issues/3235) so no published crate ships `tests/` that fail to compile from crates.io (because `cargo package` strips path-only unpublished dev-dependencies like `rind-test-support`), and enforce this mechanically in `admin/audit` so future adapters or tests cannot regress it.

Non-goals: publishing `rind-test-support` on crates.io, removing workspace integration tests from git, changing adapter public APIs, or rewriting in-crate `src/` `#[cfg(test)]` unit tests that import `rind_test_support` (e.g., `rind-rustls/src/sign.rs:406` and `rind/src/test.rs:4-5`, which `exclude = ["tests/**"]` cannot exclude; file a separate issue if `cargo test --lib` on published tarballs should also be supported).

## Plan

All six remaining published adapters (`rind-rustls`, `rind-jsonwebtoken`, `rind-dimpl`, `rind-object-store`, `rind-rcgen`, and `rind-str0m`) list `rind-test-support = { path = "../rind-test-support" }` in `[dev-dependencies]` (and `rind-rcgen` also has a versionless path dev-dependency on `rind-rustls = { path = "../rind-rustls" }`) and import `rind_test_support` inside `tests/` (including `zeroing.rs`, `hkdf.rs`, `provider.rs`, and `interop.rs`), whereas only `rind-ring` and `rind-aws-lc-rs` currently set `exclude = ["tests/**"]` (from [PR #3234](https://github.com/kixel-ai/rind/pull/3234)).

1. **Exclude uncompilable workspace-only tests from published crate tarballs:**
   - Add `exclude = ["tests/**"]` (with a one-line comment matching `rind-ring/Cargo.toml:13-14`) to `rind-rustls/Cargo.toml`, `rind-jsonwebtoken/Cargo.toml`, `rind-dimpl/Cargo.toml`, `rind-object-store/Cargo.toml`, `rind-rcgen/Cargo.toml`, and `rind-str0m/Cargo.toml` (also audit `rind/Cargo.toml` and any other published workspace crate to confirm none packages `tests/` referencing a versionless path dev-dependency).
2. **Enforce mechanically in `admin/audit`:**
   - Add a fast offline check in `admin/audit` (run by `admin/audit check` in PR CI) inspecting every published workspace crate's `Cargo.toml` and `tests/`: if a published crate has any versionless path `[dev-dependencies]` entry (which `cargo package` strips regardless of whether the target sets `publish = false`, covering both `rind-test-support` and `rind-rcgen`'s `rind-rustls = { path = "../rind-rustls" }`) and does not exclude `tests/**` when `tests/` exists, fail loudly with a clear message.
   - Add a negative unit test in `admin/audit-test` proving that removing `exclude = ["tests/**"]` from a published crate with a versionless path dev-dependency (both unpublished and published path targets) is rejected.
3. **Verify:**
   - Run `cargo package --no-verify --allow-dirty` (or `--offline` / list) on every published workspace crate and confirm none packages `tests/` that import `rind_test_support` or any other versionless path dev-dependency.
   - Run `admin/audit check`, `admin/audit-test`, and `just ci`.

## Hosts

- linux - runs `cargo package`, `admin/audit`, and `just ci`

## Closes

- [#3235](https://github.com/kixel-ai/rind/issues/3235)
