# [M] Remove rind-openssl

## Goal

`rind-openssl` (the OpenSSL 3 provider) and all of its CI, release, fuzzing, script, and Nix infrastructure are completely removed from the repository, with `just ci` and `quest check` passing cleanly.

Non-goals: removing OpenSSL as a benchmark comparison target in `rind-bench` (keep `rind-bench`'s optional OpenSSL comparison intact), or editing the latest `rind-openssl-v*` GitHub release notes with a deprecation notice (handled by [deprecate-registries](/quest/m0/slim-down/deprecate-registries.md)).

## Plan

Decided 2026-12-11 (maintainer, `/quest-plan`): ✅ remove `rind-openssl` along with `rind-dart` and `rind-python` so `rind` carries no C-ABI provider bindings (rejected: keeping `rind-openssl`).

Delete and clean up every `rind-openssl` touchpoint:

- Remove `rind-openssl/` and its workspace member entry in `Cargo.toml` (plus `Cargo.lock` refresh).
- Remove `.github/workflows/openssl-libraries.yml`, the `openssl`, `openssl-libraries`, and `openssl-release` jobs from `.github/workflows/release.yml`, and the `[[package]] name = "rind-openssl"` block from `.release-plz.toml`.
- Remove `sh/openssl.sh`, `sh/openssl-library.sh`, `sh/openssl-smoke.sh`, `sh/openssl-unreleased.sh`, and all `rind-openssl` / `openssl-libraries` entries in `sh/dispatch.sh`, `sh/alert.sh`, `.github/workflows/alert.yml`, `sh/release-check.sh`, `sh/backends.sh`, `sh/select.sh`, `sh/select-jobs.sh`, and `flake.nix` (`openssl` devShell unless `rind-bench` still uses it).
- Remove `fuzz/fuzzer/openssl.rs` and `fuzz/fuzzer/openssl_pq.rs`, their `fuzz/Cargo.toml` entries, and references in `.github/workflows/fuzz.yml`, `sh/fuzz-seed.sh`, `sh/fuzz-replay.sh`, and `admin/ctgrind`.
- Remove `rind-openssl` entries in `supply-chain/config.toml`, `deny.toml`, `admin/structure`, `admin/audit-scope`, `admin/test-scope`, `admin/coverage`, `README.md`, `MIGRATING.md`, `TESTING.md`, `AUDIT-SCOPE.md`, `CONTRIBUTING.md`, `SECURITY.md`, `UPSTREAM.md`, and `site/`.
- Verify with `just ci` and `quest check`.
