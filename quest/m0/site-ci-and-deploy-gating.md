# [S] Drop headless Chrome from site checks and gate site-deploy on real site or release changes

## Goal

Remove `site/scripts/browser.ts` and headless Chrome checks/plumbing (cleaning up unused browser/WebView references in `sh/site.sh`, `flake.nix`, `site/astro.config.ts`, `.github/workflows/site-deploy.yml`, and `UPSTREAM.md` while keeping `bun test` and `site/scripts/check.ts`), move the `proofs/README.md` heading assertions (`#trust-base` and `#curve25519-daleks-proofs`) into a fast `pr`-tier check and remove `proofs/README.md` from `site/inputs.txt` and `[tests.site]`, gate `.github/workflows/site-deploy.yml`'s `push` trigger on `site/**` plus the full `site/inputs.txt` path list (verified by `sh/test-dispatch.sh`), and trigger post-release redeploys on `main` only when `.github/workflows/release.yml` actually publishes a crate.

Non-goals: changing site content or rendering, weakening `site/scripts/check.ts`'s link or CSP checks, or broadening `environment: site`'s `main`-only deployment rule.

## Plan

Decided 2026-12-15 (maintainer, `/quest-import` of [kixel-ai/rind#2069](https://github.com/kixel-ai/rind/issues/2069)):
- ✅ Drop `site/scripts/browser.ts` (headless Chrome) altogether and rely on `bun test` + `site/scripts/check.ts` (rejected: keep `browser.ts` for site/content changes, or move `browser.ts` into `site-deploy.yml`).
- ✅ Replace the issue's `push: tags:` trigger with a `main`-authorized dispatch from `release.yml` only when a crate actually publishes (rejected: `push: tags: ['*-v*']`, which fails `environment: site`'s `main`-only deployment rule, or leaving `workflow_run: [Release]` unchanged).

- Delete `site/scripts/browser.ts` and remove its invocation from `sh/site.sh`, leaving `bun install --frozen-lockfile`, `bun test`, and `bun run build` (which runs `site/scripts/check.ts`).
- Remove `BUN_CHROME_PATH = pkgs.lib.getExe pkgs.chromium` and the headless-Chromium comment from `devShells.site` in `flake.nix`, delete the now-unused `### Bun.WebView leaves calls pending` entry from `UPSTREAM.md`, and update browser-check comments in `site/astro.config.ts` and `.github/workflows/site-deploy.yml`.
- Add a fast `pr`-tier assertion (e.g. in `admin/ledger check` or `admin/audit check`, with a negative test for heading rename/removal) verifying every anchor the site links in `proofs/README.md`: `#trust-base` (from `site/src/lib/verified.ts:134` and `README.md:48,1183`) and `#curve25519-daleks-proofs` (from `benchmarks/verified.toml:446` via `benchmarks/report.json`, rendered at `site/src/pages/verified.astro:138` and `site/src/lib/verified.ts:197`). Allow exactly those externally checked anchors in `site/scripts/check.ts`, and remove `proofs/README.md` from `site/inputs.txt` and `quest.toml`'s `[tests.site]`.
- Add `paths:` to `.github/workflows/site-deploy.yml`'s `push` trigger covering `site/**`, `.github/workflows/site-deploy.yml`, and every file in `site/inputs.txt`. Extend `sh/test-dispatch.sh` to assert that `site/inputs.txt`, `quest.toml`'s `[tests.site]`, and `site-deploy.yml`'s `push.paths` agree.
- Remove `workflow_run: [Release]` from `site-deploy.yml`, and add a `main`-authorized `workflow_dispatch` step at the end of `.github/workflows/release.yml`'s `release` job guarded on actual crate publication (`steps.crate-subjects.outputs.present == 'true'`, after publish/attestation so crates.io holds the new version), preserving `environment: site`'s `main`-only boundary. Verify that draft-only release PR updates trigger no deploy, real publishes dispatch `site-deploy.yml` on `main`, and edits to a non-`site/` file in `site/inputs.txt` still trigger `site-deploy.yml`.

## Closes

- [#2069](https://github.com/kixel-ai/rind/issues/2069)
