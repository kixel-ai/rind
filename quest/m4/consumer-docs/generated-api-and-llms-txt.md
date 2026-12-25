# [M] Generate /api.md from rustdoc JSON, expose API map and compat matrix, and upgrade /llms.txt

## Goal

Give cold-start coding agents single-fetch, mechanically accurate API and migration documentation through `/llms.txt` and repo-root `llms.txt` without hand-maintained signature or compatibility prose that rots across pre-1.0 changes:

- Add `admin/api-cheatsheet` (`--write` / `--check`, reusing `admin/adapter-api`'s pinned rustdoc JSON extraction) to generate `docs/api-cheatsheet.md` directly from `rind`'s rustdoc JSON, prepended with a compact hand-written "Top Anti-Hallucination & Security Rules" + `rind::Error` table so `/api.md` automatically tracks every `m1`/`m4` public API change.
- Render three new site pages (HTML + `.md` twins) directly from existing repository sources at `bun run build` time (keeping `site-deploy.yml` Rust-free and adding zero new committed generated markdown beyond `docs/api-cheatsheet.md`):
  - `/api` (`/api.md`) from `docs/api-cheatsheet.md`.
  - `/from/api-map` (`/from/api-map.md`) from `docs/migrating/guide.md`'s full `ring`/`aws-lc-rs` → `rind` API mapping tables (which `site/src/lib/from.ts` currently strips out).
  - `/from/matrix` (`/from/matrix.md`) rendered dynamically from `rind-*/Cargo.toml`'s `[package.metadata.rind.api]` (`omitted`, `skip`, features) and `rind/Cargo.toml`.
  - `/platforms` (`/platforms.md`) from `docs/platforms.md` + `docs/randomness.md`'s consumer-facing `no_std`, `getrandom 0.4`, `wasm32-unknown-unknown`, debug-profile override, and `Dit` setup.
- Upgrade `site/src/pages/llms.txt.ts` with a compact machine header (latest crates.io versions from `registry.ts`, MSRV, `rind` Cargo features, pointer to `docs/migrating/agent-playbook.md`) and grouped sections for direct API integration, drop-in migration, and verification/benchmarks, plus a static repo-root `llms.txt` index (pointing to `https://rind.kixel.me/llms.txt` for live published versions and linking the checked-in docs directly, without registry versions) whose links `site/scripts/check.ts` validates.

Non-goals: adding Rust/Cargo to `devShells.site` or `.github/workflows/site-deploy.yml`, checking in generated compatibility matrix markdown, or editing `.github/CODEOWNERS`-protected proof files.

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` consumer-docs & migration audit):
- ✅ Generate `/api.md` (`docs/api-cheatsheet.md`) mechanically from `rind`'s rustdoc JSON rather than hand-writing signatures or deferring until after `m4/api-cleanup` (rejected: deferring native API docs until after `m4/api-cleanup`; hand-maintaining `docs/api-cheatsheet.md`).
- ✅ Single-source `/from/api-map.md` from `docs/migrating/guide.md` and generate `/from/matrix.md` at site build time from `[package.metadata.rind.api]` metadata (rejected: duplicating standalone `from-*.md` files; keeping `guide.md`'s API tables absent from `/llms.txt`).

Implementation steps:

1. **Rustdoc-JSON API cheat-sheet generator (`admin/api-cheatsheet` + `docs/api-cheatsheet.md`):**
   - Build `admin/api-cheatsheet` (`--write` / `--check`, with unit tests) using the same `RUSTC_BOOTSTRAP=1 cargo rustdoc -p rind --output-format json` pipeline as `admin/adapter-api`.
   - Render a dense, deterministic Markdown cheat sheet (`docs/api-cheatsheet.md`) grouped by public module (`aead`, `aead::gcm`, `aead::quic`, `cipher`, `key_wrap`, `digest`, `hmac`, `hkdf`, `pbkdf2`, `argon2`, `agreement`, `kem`, `hpke`, `ecdsa`, `ed25519`, `rsa`, `ml_dsa`, `slh_dsa`, `encoding`, `constant_time`, `rand`, `cpu`, top-level `KeyPair`/`Boxed`/`Error`) showing exact public signatures, `Result` vs infallible returns, `#[must_use]`, and `#[cfg(feature = ...)]` gates, prefixed with a short curated "Top Anti-Hallucination & Security Rules" block (maintained cleanly between markers or from a small header template in the script).
   - Wire `admin/api-cheatsheet --check` into `sh/dispatch.sh` and `quest.toml` (under `[tests.adapters]` or a dedicated task triggered strictly on `rind/src/`, `rind/Cargo.toml`, `docs/api-cheatsheet.md`, and `admin/api-cheatsheet`—never on proof-only PRs).
2. **Site pages & build-time compatibility matrix (`site/src/lib/`, `site/src/pages/`):**
   - Add `/api` (`docs/api-cheatsheet.md`), `/from/api-map` (all sections of `docs/migrating/guide.md` before `## Crates with their own crypto backend`, rebasing relative links cleanly), `/from/matrix` (parsed directly from `rind/Cargo.toml` and every adapter's `Cargo.toml` `[package.metadata.rind.api]` + `[features]` via `Bun.TOML.parse`), and `/platforms` (`docs/platforms.md` + `docs/randomness.md`) to `site/src/lib/pages.ts` so every page automatically gets HTML, a `.md` twin, a sitemap entry, and link checking in `site/scripts/check.ts`.
   - Add unit tests under `site/src/lib/` verifying `/from/api-map`, `/from/matrix`, `/api`, and `/llms.txt` generation.
3. **Upgrade `/llms.txt` and repo-root `llms.txt`:**
   - Update `site/src/pages/llms.txt.ts` to emit a concise version/MSRV/Cargo-features header (read from `Cargo.toml` and `rind/Cargo.toml`, plus published adapter versions from `registry.ts`) and three grouped sections (`## Integrate rind directly`, `## Drop-in migration`, `## Verification and benchmarks`), linking `docs/migrating/agent-playbook.md` directly.
   - Add a static repo-root `llms.txt` (pointing canonically to `https://rind.kixel.me/llms.txt` for live crates.io versions and listing the stable in-repo doc/adapter paths directly, omitting live registry versions so crates.io releases never break `site-deploy.yml`, 6-hourly deploys, or PR `site` checks). Have `site/scripts/check.ts` validate that every path and URL in repo-root `llms.txt` resolves without comparing it byte-for-byte against `site/dist/llms.txt`.
   - Update `site/inputs.txt` and `quest.toml` (`[tests.site].paths`) for all newly read inputs (`docs/api-cheatsheet.md`, `docs/platforms.md`, `docs/randomness.md`, `rind/Cargo.toml`, `Cargo.toml`, `llms.txt`), and update `.github/workflows/site-deploy.yml` (`push.paths`) plus `sh/test_affected.py`'s `test_site` `prose` set for the quoted prose pages (`docs/api-cheatsheet.md`, `docs/platforms.md`, `docs/randomness.md`).
4. **Verify:** run `just ci` (`site`, `adapters`, `shell`, `audit`) and confirm `sh/test_affected.py` and `site/scripts/check.ts` pass cleanly with zero broken links or anchors.

## Related

- [Single-source adapter rustdoc, enrich swap READMEs, and fix unsafe doctests and stale docs](/quest/m4/consumer-docs/single-source-adapter-docs-and-fixes.md) - enriches the adapter READMEs and fixes stale entries in `docs/migrating/guide.md`
- [Ship doctested docs/cookbook.md, rind/examples/, and an isolated zero-legacy-crypto examples/ workspace](/quest/m4/consumer-docs/doctested-cookbook-and-isolated-examples.md) - adds `/cookbook.md` to `site/src/lib/pages.ts` and `/llms.txt`
- [Explicit additive std, alloc, and wasm_js Cargo features and cfg-gated ctgrind](/quest/m4/api-cleanup/cargo-features-std-alloc-wasm.md) - updates `rind/Cargo.toml` features reflected in `/api.md` and `/llms.txt`
