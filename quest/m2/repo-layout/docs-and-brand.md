# [M] Consolidate documentation into docs/ and preserve published brand and prompt URLs

## Goal

Move the 13 non-standard root Markdown documents plus `patch/RUSTCRYPTO.md` into `docs/` (leaving only `README.md`, `AGENTS.md`, `CONTRIBUTING.md`, `SECURITY.md`, `LICENSE`, `REVIEW.md`, and a short root `MIGRATE.md` pointer directing agents fetching `raw.githubusercontent.com/.../main/MIGRATE.md` from published `rind` 0.4/0.5 READMEs to `docs/migrating/agent-playbook.md`), keep `docs/compatibility.md` as its own whole-generated file linked from `docs/platforms.md`, and preserve `admin/{logo.png,wordmark.svg,wordmark-light.svg}` at their existing paths so already-published crates.io/docs.rs pages keep their images while future releases point at `site/` / `docs/`.

Non-goals: rewriting technical content beyond updating paths/cross-links, changing `rind.kixel.ai` public URLs, touching `rind/README.md` (already a symlink to `../README.md`), deleting `admin/{logo.png,wordmark*.svg}`, editing `.github/workflows/prove.yml` or `admin/prove` (deferred to [unify-tools-and-thirdparty](/quest/m2/repo-layout/unify-tools-and-thirdparty.md) to keep proof-cache invalidation single), or moving `proofs/README.md` or per-crate `README.md` files.

## Plan

Settled 2026-12-11 (maintainer, `/quest-plan` + review): ✅ move docs into `docs/` without root stubs for human docs (accepting that already-published pre-1.0 crates.io/docs.rs `blob/main/*.md` links — `PLATFORMS.md`, `MIGRATING.md`, `BENCHMARKS.md`, `ARCHITECTURE.md`, `AUDIT.md`, `STABILITY.md`, `ALGORITHMS.md`, and `TESTING.md` — will 404 while future releases point at `docs/`), keep published `raw.githubusercontent.com` image URLs (`admin/logo.png`, `admin/wordmark.svg`, `admin/wordmark-light.svg`) serving in place, and keep a tiny root `MIGRATE.md` pointer so published migration prompts (`README.md:115`) keep working (rejected: breaking published crates.io/docs.rs images or migration prompts; keeping root stubs for all docs; leaving `MIGRATING.md` and `BENCHMARKS.md` at root permanently).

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
   - `MIGRATE.md` → `docs/migrating/agent-playbook.md` — leave a tiny 3-line root `MIGRATE.md` pointer telling agents to read `docs/migrating/agent-playbook.md` (so published `rind` 0.4/0.5 prompts fetching `raw.githubusercontent.com/kixel-ai/rind/main/MIGRATE.md` still succeed), and update `README.md:115` to fetch `docs/migrating/agent-playbook.md` for future releases.
   - `patch/RUSTCRYPTO.md` → `docs/migrating/rustcrypto-patch.md`
   - `AUDIT.md` → `docs/audit/overview.md`
   - `AUDIT-SCOPE.md` → `docs/audit/scope.md`
   - `AUDIT-FUNDING.md` → `docs/audit/funding.md`
2. **Preserve published image URLs:**
   - Keep `admin/logo.png`, `admin/wordmark.svg`, and `admin/wordmark-light.svg` in place because already-published immutable releases on crates.io and docs.rs embed `https://raw.githubusercontent.com/kixel-ai/rind/main/admin/{logo.png,wordmark.svg,wordmark-light.svg}` in `README.md:3-4` (`rind/README.md` symlink) and adapter `README.md` / `src/lib.rs` doc headers.
   - Copy the brand assets into `site/` (if needed for future releases / `rind.kixel.ai`) and update `README.md` and crate doc links for future releases (`blob/main/docs/...` and `site/` or `rind.kixel.ai` image URLs) so `admin/` assets can eventually be retired once pre-1.0 releases age out.
3. **Update generators, checks, and links without touching proof keys:**
   - Update `admin/audit`, `admin/testing`, `admin/bench-report`, `admin/prove-bytes` (`docs/algorithms.md`), `admin/x86-cpu`, `admin/ledger`, `sh/dispatch.sh`, `site/inputs.txt`, `site/src/lib/`, and every internal Markdown link across root docs, crate READMEs, and `quest/`.
   - **Do not edit `.github/workflows/prove.yml` or `admin/prove` here** (their `ALGORITHMS.md` path filter and `UPSTREAM.md` comment updates move in [unify-tools-and-thirdparty](/quest/m2/repo-layout/unify-tools-and-thirdparty.md) so HOL Light and Lean keys invalidate only once; daily scheduled `prove.yml` still checks `docs/algorithms.md` through `admin/prove-bytes` in the interim).
4. **Validation:** run `just ci` covering `site`, `audit`, `testing`, `compat`, `bench`, `ledger`, `quest`, confirm `.github/workflows/prove.yml` and `admin/prove` are untouched, and run `cargo package --list -p rind` to verify intact `rind/README.md` packaging.
