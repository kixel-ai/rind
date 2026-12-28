# [S] Expose API map and platforms pages on the site and upgrade /llms.txt

## Goal

Surface existing checked-in migration and platform docs directly on `rind.kixel.me` and `/llms.txt` with zero new generators, zero committed generated Markdown, and zero Rust CI coupling:

- Render two new site pages (HTML + `.md` twins) directly from existing checked-in sources at `bun run build` time:
  - `/from/api-map` (`/from/api-map.md`) from `docs/migrating/guide.md`'s full `ring`/`aws-lc-rs` → `rind` API mapping tables (which `site/src/lib/from.ts` currently strips out).
  - `/platforms` (`/platforms.md`) assembled from `docs/randomness.md` plus the consumer setup sections of `docs/platforms.md` (`no_std`, WASM, and `## Debug builds` — explicitly excluding the per-architecture assembly inventory and Intel MCDT sections that name `verified-garbage`, which `AGENTS.md` and `site/scripts/check.ts:49-51` forbid on the website).
- Upgrade `site/src/pages/llms.txt.ts` with a compact machine header (latest crates.io versions from `registry.ts`, MSRV, `rind` Cargo features, pointer to `docs/migrating/agent-playbook.md` and `https://docs.rs/rind`) and grouped sections for direct API integration, drop-in migration, and verification/benchmarks.

Non-goals: building a `RUSTC_BOOTSTRAP=1` rustdoc-JSON Markdown generator (`admin/api-cheatsheet`) or committing generated `docs/api-cheatsheet.md` with a new PR drift gate (`docs.rs/rind` already generates full rustdoc), building a `/from/matrix` TOML-parsing route, maintaining a duplicate static repo-root `llms.txt` file (all trimmed in W8-P7 to avoid generator/drift ceremony), adding Rust/Cargo to `devShells.site` or `.github/workflows/site-deploy.yml`, or editing `.github/CODEOWNERS`-protected proof files.

## Plan

Trimmed 2026-12-26 (W8-P7 adversarial audit, narrowing the 2026-12-25 consumer-docs audit): ✅ render `/from/api-map` and `/platforms` from existing checked-in docs at `bun run build` time and upgrade `site/src/pages/llms.txt.ts` (linking `docs.rs/rind`), without adding an unstable rustdoc-JSON generator, committed `docs/api-cheatsheet.md`, `/from/matrix`, or duplicate repo-root `llms.txt` (rejected: committing generated API cheatsheet markdown and adding another PR drift gate on every `rind/src/` edit).

Implementation steps:

1. **Add `/from/api-map` and `/platforms` site pages (`site/src/lib/`, `site/src/pages/`):**
   - Add `/from/api-map` (all sections of `docs/migrating/guide.md` before `## Crates with their own crypto backend`, rebasing relative links cleanly) and `/platforms` (composing `docs/randomness.md` with only the consumer setup sections of `docs/platforms.md` — WASM, `no_std`, and `## Debug builds` — so zero banned LLM-generated project names ever reach the built HTML or `.md` twin, with zero exemptions in `site/scripts/check.ts`) to `site/src/lib/pages.ts` so both automatically get HTML, `.md` twins, sitemap entries, and link checking in `site/scripts/check.ts`.
   - Add unit tests under `site/src/lib/` verifying `/from/api-map`, `/platforms`, and `/llms.txt` generation.
2. **Upgrade `site/src/pages/llms.txt.ts`:**
   - Emit a concise version/MSRV/Cargo-features header (read from `Cargo.toml` and `rind/Cargo.toml`, plus published adapter versions from `registry.ts`) and three grouped sections (`## Integrate rind directly` linking `https://docs.rs/rind` and `/cookbook.md` once landed, `## Drop-in migration` linking `docs/migrating/agent-playbook.md` and `/from/api-map.md`, and `## Verification and benchmarks`).
   - Update `site/inputs.txt`, `quest.toml` (`[tests.site].paths`), `.github/workflows/site-deploy.yml` (`push.paths`), and `sh/test_affected.py`'s `test_site` `prose` set for `docs/platforms.md`, `docs/randomness.md`, `rind/Cargo.toml`, and `Cargo.toml`.
3. **Verify:** run `just ci` (`site`, `shell`, `audit`) and confirm `sh/test_affected.py` and `site/scripts/check.ts` pass cleanly with zero broken links or anchors.

## Related

- [Ship doctested docs/cookbook.md and publish /cookbook on the site](/quest/m4/consumer-docs/doctested-cookbook-and-isolated-examples.md) - adds `/cookbook.md` to `site/src/lib/pages.ts` and `/llms.txt`
- [Explicit additive alloc and wasm_js Cargo features](/quest/m4/api-cleanup/cargo-features-std-alloc-wasm.md) - updates `rind/Cargo.toml` features reflected in `/llms.txt`
