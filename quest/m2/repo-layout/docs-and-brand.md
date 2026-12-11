# [M] Consolidate documentation into docs/ and move brand assets to site/

## Goal

Move the 12 non-standard root Markdown documents into `docs/` with no root redirect stubs (keeping only `README.md`, `AGENTS.md`, `CONTRIBUTING.md`, `SECURITY.md`, `LICENSE`, and `REVIEW.md` at root), merge `COMPATIBILITY.md` into `docs/platforms.md`, group migration and audit docs cleanly, eliminate verbatim `README.md` / `rind/README.md` duplication, and move `admin/wordmark*.svg` (and any other brand assets in `admin/`) into `site/`.

Non-goals: rewriting technical content beyond updating paths/cross-links, changing `rind.kixel.ai` public URLs, or moving `proofs/README.md` or per-crate `README.md` files.

## Plan

Settled 2026-12-11 (maintainer, `/quest-plan`): ✅ clean move into `docs/` with no root redirect stubs (rejected: keeping root stubs for `MIGRATING.md`/`MIGRATE.md`/`BENCHMARKS.md`, or leaving `MIGRATING.md` and `BENCHMARKS.md` at root permanently).

Implementation guidance:

1. **Exact document moves:**
   - `ARCHITECTURE.md` → `docs/architecture.md`
   - `ALGORITHMS.md` → `docs/algorithms.md`
   - `PLATFORMS.md` + `COMPATIBILITY.md` → `docs/platforms.md` (render the x86 CPU compatibility table from `admin/x86-cpu markdown-table` into a generated section of `docs/platforms.md`, updating `sh/dispatch.sh`'s `compat` module)
   - `TESTING.md` → `docs/testing.md`
   - `STABILITY.md` → `docs/stability.md`
   - `UPSTREAM.md` → `docs/upstream.md`
   - `BENCHMARKS.md` → `docs/benchmarks.md`
   - `MIGRATING.md` → `docs/migrating/guide.md`
   - `MIGRATE.md` → `docs/migrating/agent-playbook.md`
   - `patch/RUSTCRYPTO.md` → `docs/migrating/rustcrypto-patch.md`
   - `AUDIT.md` → `docs/audit/overview.md`
   - `AUDIT-SCOPE.md` → `docs/audit/scope.md`
   - `AUDIT-FUNDING.md` → `docs/audit/funding.md`
2. **Eliminate `README.md` duplication:**
   - Remove the manual duplicate between root `README.md` and `rind/README.md` (check whether `rind/Cargo.toml` `readme = "../README.md"` + `cargo package -p rind` and `#![doc = include_str!("../../README.md")]` work cleanly for crates.io packaging, or keep `rind/README.md` as a concise crate-focused README synced/checked only where needed).
3. **Move brand assets out of `admin/`:**
   - Move `admin/wordmark.svg`, `admin/wordmark-light.svg`, and any logo asset in `admin/` to `site/assets/` (or `site/public/`), updating `site/inputs.txt` and `site/src/`.
4. **Update all generators, checks, and links:**
   - Update `admin/audit`, `admin/testing`, `admin/bench-report`, `admin/prove-bytes`, `admin/x86-cpu`, `admin/ledger`, `sh/dispatch.sh`, `site/inputs.txt`, `site/src/lib/`, `.github/workflows/`, and every internal Markdown link across root docs, crate READMEs, and `quest/`.
5. **Validation:** run `just ci` covering `site`, `audit`, `testing`, `compat`, `bench`, `ledger`, `quest`, and `cargo package --list -p rind` to verify zero broken links or missing package files.
