# [S] Compress committed JSON and RSP test vectors with zstd

## Goal

Compress the 147 MiB of committed uncompressed JSON/RSP test vectors under `thirdparty/vectors/`, `thirdparty/acvp/`, and `thirdparty/cavp-sha1/` (including 19.5 MiB `SLH-DSA-sigVer-FIPS205.json`, 9.8 MiB `SLH-DSA-sigGen-FIPS205.json`, and 37.6 MiB Wycheproof JSONs) as `.zst` files read transparently by every Rust test, `spec-tests`, adapter test, and fuzz-seed reader (including `sh/fuzz-seed.sh` and `fuzz/oss-fuzz/Dockerfile`), shrinking repository checkout and worktree disk footprint by ~125–135 MiB while keeping offline `cargo nextest`, `admin/spec-tests`, weekly fuzzing, and OSS-Fuzz working identically with zero network access.

Non-goals: removing vectors from the repository, changing which vectors execute, adding any runtime dependency to the published `rind` crate, or moving `thirdparty/acvp/` / `thirdparty/cavp-sha1/` directories (directory consolidation stays in [unify-tools-and-thirdparty](/quest/m4/repo-layout/unify-tools-and-thirdparty.md)).

## Plan

Decided 2026-12-14 (maintainer, `/quest-plan`): ✅ compress committed JSON/RSP vector corpora with zstd (`.zst`) in place and decompress in-memory with pure-Rust `ruzstd` (updating every Rust and shell reader, including `sh/fuzz-seed.sh`, `fuzz/oss-fuzz/Dockerfile`, `admin/spec-tests` normal deps, `rind/src/test.rs`, and adapter tests) while keeping existing `cargo-vet` trust imports (rejected: C `zstd` bindings; keeping 147 MiB uncompressed).

- **Update vector syncers (`admin/sync-vectors`, `admin/sync-acvp`):**
  - Emit deterministic zstd-compressed `.zst` archives (fixed compression level, no timestamps/extra headers) for large JSON/RSP vector files (e.g., all `.json`/`.rsp`/`.txt` vector payloads > 64 KiB, preserving exact CRLF bytes inside `thirdparty/cavp-sha1/*.rsp.zst`).
  - Add `--check` parity verifying compressed payloads reproduce upstream pins deterministically.
- **Update all Rust loaders (dev-deps for published crates; normal dep for unpublished `admin/spec-tests`):**
  - Use pure-Rust `ruzstd` (zero C build overhead; works on wasm, cross targets, and Miri) as a dev-dependency for `rind` and adapters, and as a normal dependency for unpublished `admin/spec-tests` (`admin/spec-tests/Cargo.toml:9-17`, since `admin/prove:1964` builds it as a normal binary).
  - Update **every** direct vector reader across the workspace: `rind/tests/`, `rind/src/test.rs:98,118`, `rind-aws-lc-rs/tests/it/ec_public_keys.rs:657`, `rind-dimpl/tests/it/provider.rs:717`, `admin/spec-tests/`, and `fuzz/`.
  - Verify `cargo vet --locked` and `cargo deny check` stay clean (keeping existing trust imports).
- **Update shell & OSS-Fuzz corpus seeders and workflow metadata:**
  - Update `sh/fuzz-seed.sh:91,154,209` to stream `.json.zst` through `zstd -dc` into `jq` (and add `zstd` to `fuzz/oss-fuzz/Dockerfile:13` and the `default`/fuzz Nix shells as needed) so weekly `.github/workflows/fuzz.yml:156` and OSS-Fuzz (`fuzz/oss-fuzz/build.sh:20`) keep seeding cleanly.
  - Sweep `prove.yml`, `quest.toml`, `sh/dispatch.sh`, `admin/testing`, and `thirdparty/*/README.md` for `.json`/`.rsp` glob assumptions.
- **Validation:** measure `du -sh thirdparty/vectors thirdparty/acvp thirdparty/cavp-sha1` before and after, run `just ci`, `admin/prove spec-tests`, AND `sh/fuzz-seed.sh` into a temporary directory (verifying identical vector and seed counts with zero regressions).

## Related

- [Unify sh/ and admin/ into tools/ and consolidate thirdparty/, proofs/verified.toml, and proof-coupled docs](/quest/m4/repo-layout/unify-tools-and-thirdparty.md) - consolidates `thirdparty/vectors/` directory layout
- [Extract integration tests and differential oracles into rind-tests](/quest/m0/dev-speed/extract-rind-tests-and-oracles.md) - shares test vector loader helpers
