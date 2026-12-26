# [XS] Tighten README positioning, fix broken proof links, and remove stale benchmark bullets

## Goal

Make `README.md`'s first screen and proof/benchmark claims immediately credible and accurate without adding new generator machinery to `CODEOWNERS`-owned `admin/bench-report`:

- State the scope of Rind's `✓` (audited foundations + signed Rind declarations) vs `?` (unaudited foundations) vs release-ELF drop-zeroing clearly up front, replace `"LLM slop"` (`README.md:27`) with plain engineering framing, elevate zero-C/WASM/`no_std`/Arm DIT + Intel MCDT differentiators, and list all eight published adapters plus `rind-patch`.
- Fix the six proof summary bullets (`Correctness`, `Constant time`, `Memory safety`, `No panics`, `Input validation`, `Zeroing`) so they link to real overview/coverage/trust-base anchors rather than unaudited `?` files or bare `PanicFree.lean`.
- Replace or delete the drifted hand-written AES-GCM bullets (`README.md:70-77`) with a concise pointer to the generated table and `docs/benchmarks.md` plus a one-line ThinLTO + Apple Silicon `Dit::hold()` methodology note, and update `site/src/lib/landing.ts` / `site/src/lib/readme.test.ts` so `rind.kixel.me` parses the revised `README.md` cleanly.

Non-goals: adding 5 new auto-generated marker blocks or conditional BoringSSL/build-cost generators to `CODEOWNERS`-owned `admin/bench-report` (trimmed in W8-P7 — keep only the existing generated README table and avoid new generator churn), running hardware benchmarks ([bench-report-refresh](/quest/m5/bench-report-refresh.md)), or creating marketing/social-media launch copy. Never name LLM-generated proof projects in `README.md` or `site/`.

## Plan

Trimmed 2026-12-26 (W8-P7 adversarial audit, narrowing the 2026-12-25 positioning audit): ✅ edit `README.md` and `site/src/lib/{landing,readme}.ts` directly without touching `CODEOWNERS`-owned `admin/bench-report` or inventing new marker-delimited README generators (rejected: adding five new generated README blocks and conditional build-cost/BoringSSL machinery to `admin/bench-report`).

Implementation steps:

1. **Tighten `README.md`:**
   - Replace `"LLM slop marked ✓ ..."` (`README.md:27`) with plain engineering prose distinguishing `✓` (machine-checked over audited foundations + signed declarations) from `?` (unaudited models or unsigned declarations).
   - Surface zero-C toolchain, `no_std` + WASM, Arm `Dit::hold()` + Intel MCDT, and all eight published adapters plus `rind-patch` (keeping the concise quick-copy snippets `site/src/lib/landing.ts` quotes).
   - Fix the six proof summary links so none points at an unaudited `?` file or isolated `PanicFree.lean`.
   - Remove the drifted hand-written AES-GCM bullets (`README.md:70-77`), letting the existing generated comparison table and `docs/benchmarks.md` carry the numbers, and add one sentence noting `[profile.bench] lto = "thin"` and Apple Silicon's `Dit::hold()`.
2. **Sync `site/` parser and verify:**
   - Update `site/src/lib/landing.ts`, `site/src/lib/readme.ts`, and `site/src/lib/readme.test.ts` for the revised sections.
   - Run `just ci` (`site`, `bench`, `audit`) and confirm `site/scripts/check.ts` passes with zero banned names and zero broken links.

## Related

- [Refresh the benchmark report before rind 0.7.0](/quest/m5/bench-report-refresh.md) - refreshes `benchmarks/data/*.json` and the existing generated README table
- [Enforce replay freshness on the site and add a separate constant-time badge](/quest/m1/foundations/replay-freshness-and-ct-badge.md) - coordinates `✓` functional-vs-CT legend wording across `README.md` and `site/`
