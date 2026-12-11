# [L] Group workspace crates into adapters/, bindings/, fips/, and tools/crates/

## Goal

Relocate flat root crates and scattered fixtures into domain directories — `adapters/` (the 14 published Rust ecosystem adapters), `bindings/` (`rind-python`, `rind-dart`, `rind-openssl`), `fips/` (`rind-fips` including `module/`, `rind-acvp`), `tools/crates/` (`rind-bench`, `rind-cpuid`, `rind-timing`, `rind-fuzz` modernized to edition 2024 with shared backend cfg, `rind-tests`, `rind-oracles`, `spec-tests`, `wasm-fixture`), and `tools/fixtures/` (`patch/`, `build-cost/`) — keeping `rind/` (and `rind-low/` if extracted) at root, with zero public crate-name, version, or API changes.

Non-goals: moving `rind/` or `rind-low/` out of root (avoids Charon/Aeneas and proof-path churn), changing any crate's published name or release pipeline semantics, or changing `rind/src/` internals.

## Plan

Settled 2026-12-11 (maintainer, `/quest-plan` + review): ✅ gate crate directory moves on `m0/dev-speed`, keep `rind/` at root, modernize `fuzz/` → `tools/crates/rind-fuzz/` to edition 2024 sharing backend-selection cfg instead of duplicating `rind/build.rs`, keep `.claude/rules/adapters.md` covering both `adapters/**` and `bindings/**`, and accept that immutable pre-1.0 `pubspec.yaml`/`pyproject.toml`/README `tree/main/rind-*` links on already-published releases will point at old paths while future releases use the new paths (rejected: moving `rind/` into `crates/`, running unblocked against `m0/dev-speed`, narrowing `adapters.md` to exclude `bindings/**`, or leaving `fuzz/` on edition 2021).

Implementation guidance:

1. **Workspace directory layout:**
   - `adapters/`: `rind-aead`, `rind-aws-lc-rs`, `rind-digest`, `rind-dimpl`, `rind-jsonwebtoken`, `rind-kem`, `rind-object-store`, `rind-openmls`, `rind-rand-core`, `rind-rcgen`, `rind-ring`, `rind-rustls`, `rind-signature`, `rind-str0m`.
   - `bindings/`: `rind-dart`, `rind-openssl`, `rind-python`.
   - `fips/`: `rind-acvp`, `rind-fips` (keeping `rind-fips/module`).
   - `tools/crates/`: `rind-bench`, `rind-cpuid`, `rind-fuzz` (from `fuzz/`), `rind-oracles`, `rind-tests`, `rind-timing`, `spec-tests` (from `admin/spec-tests/`), `wasm-fixture` (from `admin/wasm-fixture/`).
   - `tools/fixtures/`: `patch/` (from `patch/fixture/`, removing empty top-level `patch/` once `patch/RUSTCRYPTO.md` has moved to `docs/`), `build-cost/` (from `admin/build-cost-fixtures/`).
2. **Modernize `rind-fuzz` (`tools/crates/rind-fuzz/`):**
   - Upgrade from `edition = "2021"` to `edition = "2024"` to match the rest of the workspace.
   - Replace `fuzz/build.rs`'s duplicated backend-detection logic with the shared backend-cfg helper established by `m0/dev-speed` (`extract-rind-low`), and update any relative `#[path]` includes into `rind-tests` / `rind-oracles`.
3. **Update manifests, rules, site, CI, and scripts:**
   - Update root `Cargo.toml` workspace `members` (sorted by group) and relative `path = "..."` dependencies across all crates and `tools/fixtures/`.
   - Update `.claude/rules/adapters.md` to `paths: ["adapters/**", "bindings/**"]` so `rind-openssl` (OpenSSL 3 provider), `rind-python` (`pyrind-cryptography`), and `rind-dart` (`rind_cryptography`) stay governed by the upstream-API adapter rule alongside Rust adapters.
   - Update `repository` / `Documentation` / README `tree/main/rind-*` URLs in `bindings/rind-dart/pubspec.yaml`, `bindings/rind-dart/cryptography/pubspec.yaml`, `bindings/rind-python/pyproject.toml`, `bindings/rind-python/cryptography/pyproject.toml`, and adapter READMEs (`rind-str0m`, etc.) so subsequent releases link to the new paths.
   - Update `sh/dispatch.sh` (simplifying path scopes to `^(adapters|bindings|fips|tools/crates)/`), `site/inputs.txt` + `site/src/lib/`, `.github/workflows/` (`python.yml`, `dart-libraries.yml`, `dart-release.yml`, `openssl-libraries.yml`, `fuzz.yml`, `bench.yml`, `build.yml`, `prove.yml`, `timing.yml`, `release.yml`, `x86-cpu.yml`), `flake.nix`, and `admin/` / `sh/` path references.
   - Verify `.release-plz.toml` and `supply-chain/config.toml` resolve workspace paths cleanly (`cargo vet --locked`).
4. **Cross-repo follow-up on merge:**
   - Once `adapters/rind-rustls` lands on `main`, file a follow-up issue in `moq-dev/web-transport` to update `rs/web-transport-quinn/README.md:73`'s link from `tree/main/rind-rustls` to `tree/main/adapters/rind-rustls` (do not file beforehand while the current URL is still live).
5. **Validation:** run `just ci --all`, `sh/patch.sh`, `sh/python.sh test`, `sh/dart.sh`, `sh/openssl.sh`, `just wasm`, `cargo vet --locked`, `cargo deny check`, and verify `site/` build + link checks and `rind-fuzz` compilation.

## Required

- [Cut local development and merge-queue CPU and memory 10x](/quest/m0/dev-speed/README.md) - finishes adding `rind-tests`, `rind-oracles`, and `rind-low` before relocating crates once cleanly
- [Derive crate/target/tier lists from metadata and deduplicate CI workflows](/quest/m2/repo-layout/metadata-and-ci-dedup.md) - replaces hardcoded crate regexes with metadata queries before changing crate paths
