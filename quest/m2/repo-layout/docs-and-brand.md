# [M] Consolidate documentation into docs/ and move wordmarks to site/

## Goal

Move the 13 non-standard root Markdown documents plus `patch/RUSTCRYPTO.md` into `docs/` with no root redirect stubs (keeping only `README.md`, `AGENTS.md`, `CONTRIBUTING.md`, `SECURITY.md`, `LICENSE`, and `REVIEW.md` at root), keep `docs/compatibility.md` as its own whole-generated file linked from `docs/platforms.md`, move `admin/wordmark*.svg` into `site/`, and retain `admin/logo.png` in place for already-published crates.io/docs.rs pages while pointing future releases at `site/` / `rind.kixel.ai`.

Non-goals: rewriting technical content beyond updating paths/cross-links, changing `rind.kixel.ai` public URLs, touching `rind/README.md` (already a symlink to `../README.md`), deleting `admin/logo.png`, or moving `proofs/README.md` or per-crate `README.md` files.

## Plan

Settled 2026-12-11 (maintainer, `/quest-plan` + review): ✅ move docs cleanly into `docs/` with no root redirect stubs, keep `admin/logo.png` in place so already-published crates.io/docs.rs pages keep their images, move only `wordmark*.svg` to `site/`, and accept that already-published pre-1.0 releases' GitHub `blob/main/PLATFORMS.md` and `MIGRATING.md` links will 404 while future releases point at `docs/` (rejected: deleting `admin/logo.png`; keeping root `.md` redirect stubs; leaving `MIGRATING.md` and `BENCHMARKS.md` at root permanently).

Implementation guidance:

1. **Exact document moves (13 root docs + `patch/RUSTCRYPTO.md`):**
   - `ARCHITECTURE.md` → `docs/architecture.md`
   - `ALGORITHMS.md` → `docs/algorithms.md`
   - `PLATFORMS.md` → `docs/platforms.md`
   - `COMPATIBILITY.md` → `docs/compatibility.md` (keep generated whole by `admin/x86-cpu markdown-table` and linked from `docs/platforms.md` and `README.md`; update `sh/dispatch.sh`'s `compat` module)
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
2. **Brand assets and published-package URLs:**
   - Move `admin/wordmark.svg` and `admin/wordmark-light.svg` to `site/assets/` (or `site/public/`), updating `site/inputs.txt` and `site/src/`.
   - **Keep `admin/logo.png` in place** (do not delete or move it) because already-published immutable releases on crates.io and docs.rs embed `https://raw.githubusercontent.com/kixel-ai/rind/main/admin/logo.png` in their `README.md` and `src/lib.rs` doc headers.
   - Update crate `README.md` and `src/lib.rs` doc links for future releases (`blob/main/PLATFORMS.md` → `blob/main/docs/platforms.md`, `blob/main/MIGRATING.md` → `blob/main/docs/migrating/guide.md`, and optionally copy `logo.png` into `site/` and point future releases at `rind.kixel.ai` so `admin/logo.png` can eventually be retired once pre-1.0 releases age out).
3. **Update all generators, checks, and links:**
   - Update `admin/audit`, `admin/testing`, `admin/bench-report`, `admin/prove-bytes`, `admin/x86-cpu`, `admin/ledger`, `sh/dispatch.sh`, `site/inputs.txt`, `site/src/lib/`, `.github/workflows/`, and every internal Markdown link across root docs, crate READMEs, and `quest/`.
4. **Validation:** run `just ci` covering `site`, `audit`, `testing`, `compat`, `bench`, `ledger`, `quest`, and `cargo package --list -p rind` to verify zero broken links and intact `rind/README.md` packaging.
