# [M] Remove rind-dart and rind_cryptography

## Goal

`rind-dart` (including `rind-dart/cryptography` and `rind-dart/integration`) and all Dart/Flutter CI, release, fuzzing, script, and Nix infrastructure are completely removed from the repository, with `just ci` and `quest check` passing cleanly.

Non-goals: removing `sh/ios-simulator.py` (which `build.yml`'s Rust `ios` job uses) or marking the published `pub.dev` packages discontinued (handled by [deprecate-registries](/quest/m0/slim-down/deprecate-registries.md)).

## Plan

Decided 2026-12-11 (maintainer, `/quest-plan`): ✅ remove `rind-dart` and `rind_cryptography` along with the other non-Rust bindings (rejected: keeping Dart/Flutter support or fixing its native-heap wiping advisory in-tree).

Delete and clean up every Dart/Flutter touchpoint:

- Remove `rind-dart/` and its workspace member entry in `Cargo.toml` (plus `Cargo.lock` refresh).
- Remove `.github/workflows/dart-libraries.yml`, `.github/workflows/dart-release.yml`, and the `dart`, `dart-android`, and `dart-ios` jobs from `.github/workflows/build.yml`. Keep `sh/ios-simulator.py` (used by `build.yml`'s `ios` job).
- Remove `sh/dart.sh`, `sh/dart-package.sh`, `sh/dart-library.sh`, `sh/dart-prebuilt.sh`, and all `dart` / `dart-libraries` / `Dart release` references in `sh/dispatch.sh`, `sh/alert.sh`, `.github/workflows/alert.yml`, `sh/release-check.sh`, `sh/backends.sh`, `sh/select.sh`, `sh/select-jobs.sh`, and `flake.nix` (`dart` devShell and Dart packages).
- Remove `fuzz/fuzzer/dart.rs`, its `fuzz/Cargo.toml` binary/dependency entry, and its references in `.github/workflows/fuzz.yml`, `sh/fuzz-seed.sh`, `sh/fuzz-replay.sh`, and `admin/ctgrind`.
- Remove `[policy.rind-dart]` from `supply-chain/config.toml` and any `rind-dart` / `rind_cryptography` entries in `deny.toml`, `admin/structure`, `admin/audit-scope`, `admin/test-scope`, `admin/coverage`, `README.md`, `MIGRATING.md`, `TESTING.md`, `AUDIT-SCOPE.md`, `CONTRIBUTING.md`, `SECURITY.md`, `UPSTREAM.md`, `rind/src/mid/aes_cbc.rs` comment, and `site/`.
- Update remaining open quests that mention Dart tooling or release checks (`quest/m0/dev-shell-exec.md`, `quest/m0/nightly-green/one-nightly.md`, `quest/m0/release-checks/release-gate.md`, `quest/m1/release-checks-speed.md`, `quest/m2/repo-layout/`).
- Verify with `just ci` and `quest check`.
