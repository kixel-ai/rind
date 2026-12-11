# [M] Consolidate thirdparty/{forks,vectors} and move verified.toml into proofs/

## Goal

Group all vendored full-tree upstream forks under `thirdparty/forks/` (bringing `proofs/elliptic-curve/`, `thirdparty/s2n-bignum/`, and `thirdparty/blind-rsa-signatures/` together), group all test vector corpora under `thirdparty/vectors/` (folding sibling `thirdparty/acvp/` and `thirdparty/cavp-sha1/` underneath it), and relocate `benchmarks/verified.toml` (proof-status metadata consumed by `admin/apple-bytes`, `admin/bench-report`, and `site/`) to `proofs/verified.toml`.

Non-goals: moving `proofs/verified-garbage/` or `proofs/curve25519-dalek/` (vendored Lean subsets/packages tightly integrated with `proofs/`), changing any vendored code or vector contents, or modifying `rind/src/`'s internal layering.

## Plan

Settled 2026-12-11 (maintainer, `/quest-plan`): ✅ relocate `benchmarks/verified.toml` → `proofs/verified.toml` and consolidate `thirdparty/{forks,vectors}`, while keeping `rind/src/` facade layering out of scope (rejected: touching `rind/src/` `high/` layering or leaving `elliptic-curve` and `verified.toml` split from their domains).

Implementation guidance:

1. **Consolidate forks under `thirdparty/forks/`:**
   - Move `thirdparty/s2n-bignum/` → `thirdparty/forks/s2n-bignum/`.
   - Move `thirdparty/blind-rsa-signatures/` → `thirdparty/forks/blind-rsa-signatures/`.
   - Move `proofs/elliptic-curve/` → `thirdparty/forks/elliptic-curve/` and update `proofs/lakefile.toml`'s local path dependency.
   - Update root `Cargo.toml` (`exclude`), path dev-dependencies (`rind-oracles`, `rind-bench`, `fuzz`), `admin/upstream`, `admin/regenerate`, `admin/parse-asm`, `admin/prove`, `admin/prove-bytes`, `admin/prove-fork-dependents`, `admin/audit`, `sh/dispatch.sh`, `.github/workflows/prove.yml`, and `UPSTREAM.md` (`docs/upstream.md`).
2. **Consolidate test vectors under `thirdparty/vectors/`:**
   - Move `thirdparty/acvp/` → `thirdparty/vectors/acvp/` and `thirdparty/cavp-sha1/` → `thirdparty/vectors/cavp-sha1/`.
   - Update `admin/sync-acvp`, `admin/testing`, `rind-acvp`, `rind-aws-lc-rs`, and any tests reading those paths.
3. **Move `benchmarks/verified.toml` → `proofs/verified.toml`:**
   - Update `admin/apple-bytes`, `admin/apple-bytes-test`, `admin/bench-report`, `admin/bench-report-test`, `sh/dispatch.sh` (`bench` and `ledger` modules), and `docs/` / `site/` references.
4. **Validation:** run `just ci`, `admin/regenerate` (or its fork-manifest check), `admin/apple-bytes-test`, `admin/bench-report-test`, `admin/prove-fork-dependents-test`, `admin/prove bytes`, and `cargo nextest run -p rind-acvp -p rind-aws-lc-rs`.

## Required

- [Extract rind tests and heavy differential oracles into unpublished crates](/quest/m0/dev-speed/extract-rind-tests-and-oracles.md) - relocates vector-reading tests and `blind-rsa-signatures` path deps before moving `thirdparty/` paths once
