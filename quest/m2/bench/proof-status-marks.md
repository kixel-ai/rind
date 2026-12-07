# [M] Benchmark report distinguishes full, assumption-backed, partial, and unproven proofs

## Goal

`benchmarks/verified.toml`, `admin/bench-report`, `BENCHMARKS.md`, the website's verified page, and `quest/m4/verified/README.md` distinguish full proofs (`✓`), assumption-backed proofs (`?`), partial proofs (`◐`), and unproven cells (blank) uniformly across `rind` and competitor columns.

Non-goals: closing the underlying proof gaps themselves.

## Plan

Decided 2026-12-05 (maintainer, `/quest-run`, [kixel-ai/rind#1549](https://github.com/kixel-ai/rind/pull/1549#issuecomment-7443861284)) and 2026-12-06 (maintainer, `/quest-import` settling [kixel-ai/rind#1571](https://github.com/kixel-ai/rind/issues/1571)):
- ✅ split binary `✓`/blank into four marks: `✓` (whole computation proven with no open hypothesis), `?` (full proof resting on a stated assumption), `◐` (partial proof, such as routine without glue), and blank (no proof).
- ✅ apply the four marks uniformly across both `rind` and competitor columns with explicit `status` + `note` fields in `benchmarks/verified.toml` and accessible text labels in HTML/SVG (rejected: applying `?`/`◐` to `rind` rows only while keeping competitor columns binary).

- **`benchmarks/verified.toml`:** Add an explicit `status` (`full` / `assumed` / `partial`, defaulting to `full` or required per entry) and explanatory `note` / `assumption` metadata for non-`full` entries so every `?` and `◐` row records why it is not `✓`. Audit existing rows (including any rows with stated assumptions or routine-only proofs across rind and competitors).
- **`admin/bench-report`:** Update cell rendering, legend text ("What a ✓ means", around line 2380), `benchmarks/report.json`, `BENCHMARKS.md`, `README.md`, and generated SVGs with accessible labels for each glyph.
- **Website (`site/src/lib/verified.ts`, `site/src/pages/verified.astro`):** Render all four states with matching legend, tooltips/notes, and accessible labels; run site checks.
- **Docs (`quest/m4/verified/README.md:43,55`):** Quote the 2026-12-05 maintainer decision on [kixel-ai/rind#1549](https://github.com/kixel-ai/rind/pull/1549#issuecomment-7443861284) (`Rejected: keeping the ✓ with the assumption stated, per quest/m4/verified/README.md:43`) overriding line 43 so that both stated assumptions and composition-rule preconditions that callers do not discharge (`README.md:55`) take `?` rather than `✓`.

## Closes

- [#1571](https://github.com/kixel-ai/rind/issues/1571)

## Related

- [Benchmark report refresh for rind 0.5.x](/quest/m2/bench/report-refresh.md) - touches `BENCHMARKS.md` and `benchmarks/report.json`
