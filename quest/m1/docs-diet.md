# [S] Cut root Markdown bloat and generate machine-checked algorithm tables

## Goal

Shrink the ~403 KB (~100k tokens) of root Markdown files so human and agent readers stop loading giant generated or unlinted walls of text: replace the 84 KB generated benchmark table in `README.md:50-947` with a concise highlight table linking `docs/benchmarks.md`, generate `ALGORITHMS.md`'s `Sources` section from machine-readable metadata (`admin/audit` / `admin/import-*` / `admin/upstream-licenses.toml`) instead of hand-maintaining unlinted 12.5 KB single-line rows (keeping `ALGORITHMS.md`'s checked `INVENTORY` section intact for `admin/prove-bytes`), and reformat `TESTING.md`'s 3.6 KB single-line `## Primitives` rows into diff-friendly Markdown checked by `admin/testing`.

Non-goals: moving `ALGORITHMS.md`, `TESTING.md`, or `UPSTREAM.md` into `docs/` (owned by [unify-tools-and-thirdparty](/quest/m4/repo-layout/unify-tools-and-thirdparty.md) so proof cache keys invalidate only once), removing `ALGORITHMS.md` from `.github/workflows/prove.yml` `push.paths`, or changing benchmark methodology (`quest/m5/bench-fairness/`).

## Plan

Decided 2026-12-14 (maintainer, `/quest-plan`): ✅ slim `README.md` by moving the full 84 KB generated benchmark table to `docs/benchmarks.md`, generate `ALGORITHMS.md`'s `Sources` table from machine-readable metadata, and normalize `TESTING.md`'s giant single-line rows (rejected: keeping the 84 KB table embedded in `README.md`).

- **`README.md` diet (`admin/bench-report`):**
  - Update `admin/bench-report render` so `README.md` renders a short, scannable top-level summary (e.g., ~10–15 key TLS/QUIC/PQ rows + verification badge summary, <10 KB total) with a prominent link to `docs/benchmarks.md` for the full 190 KB matrix, keeping `admin/bench-report render --check` in `just ci`.
  - Confirm `site/` (if `site/inputs.txt` reads `README.md`) still builds and renders cleanly via `sh/site.sh`.
- **Generate `ALGORITHMS.md`'s `Sources` table:**
  - Extend `admin/audit` (or a sibling generator checked in `just ci`) to emit `ALGORITHMS.md`'s `## Sources` section from the authoritative pins in `admin/import-*`, `admin/upstream-licenses.toml`, and `docs/audit/overview.md`—formatted cleanly (one bullet or sub-table per upstream instead of 12,516-character single-line rows) so it cannot drift silently, while preserving the `INVENTORY` markers checked by `admin/prove-bytes:926-929`.
- **Normalize `TESTING.md`'s `## Primitives` matrix (`admin/testing`):**
  - Reformat `TESTING.md:248-299` (currently 42 KB packed into 52 lines, up to 3,612 chars per row) into readable per-family subsections or multi-row tables and update `admin/testing` to parse and check the normalized format without losing any coverage check.
- **Validation:** run `just ci` (`admin/bench-report render --check`, `admin/testing`, `admin/audit`, `sh/site.sh`), verify `admin/prove-bytes` still validates `ALGORITHMS.md`, and report before/after byte sizes of `README.md`, `ALGORITHMS.md`, and `TESTING.md`.

## Related

- [Fix CI guardrails, Nix shell waste, prove cache-key gap, and dead admin files](/quest/m0/ci-hygiene-and-dead-files.md) - sibling repo hygiene quest
- [Unify sh/ and admin/ into tools/ and consolidate thirdparty/, proofs/verified.toml, and proof-coupled docs](/quest/m4/repo-layout/unify-tools-and-thirdparty.md) - later moves the root docs into `docs/`
