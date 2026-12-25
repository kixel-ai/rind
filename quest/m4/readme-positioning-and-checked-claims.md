# [S] Tighten README first-screen positioning and auto-generate benchmark and proof highlights

## Goal

Make `README.md`'s first screen and proof/benchmark claims immediately credible to a skeptical security or Rust engineer and mechanically incapable of drifting from `benchmarks/data/*.json` and `benchmarks/verified.toml`:

- State the scope of Rind's `✓` (audited foundations + signed Rind declarations) vs `?` (unaudited foundations) vs release-ELF drop-zeroing clearly up front, replace `"LLM slop"` with plain engineering framing, elevate zero-C/WASM/`no_std`/Arm DIT + Intel MCDT differentiators, and list all eight published adapters plus `rind-patch`.
- Fix the six proof summary bullets so they link to real overview/coverage/audit anchors rather than unaudited `?` files or bare `PanicFree.lean`.
- Auto-generate marker-delimited proof-progress, benchmark highlight, and conditional build-cost blocks in `README.md` via `admin/bench-report render` (and verify them in `--check`), replacing the drifted hand-written AES-GCM bullets, gating the BoringSSL (`boring-sys`) footnote on whether any measured host has `boringssl` rows, and adding a concise ThinLTO + Apple Silicon `Dit::hold()` methodology disclosure.
- Update `site/src/lib/landing.ts` and `site/src/lib/readme.test.ts` so `rind.kixel.me` cleanly parses the revised `README.md`.

Non-goals: running hardware benchmarks ([bench-report-refresh](/quest/m5/bench-report-refresh.md)), modifying `admin/build-cost` or adding the clean-runner build-cost workflow ([reproducible-build-cost-and-local-bench](/quest/m5/reproducible-build-cost-and-local-bench.md)), or creating any marketing/social-media launch copy. Never name LLM-generated proof projects in `README.md` or `site/`.

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` positioning/DX audit): ✅ auto-generate proof-progress, benchmark highlight, and conditional build-cost blocks in `README.md` via `admin/bench-report render` markers (replacing the drifted hand-written AES-GCM bullets, gating the BoringSSL footnote on measured hosts, removing `"LLM slop"`, and adding ThinLTO + Apple Silicon `Dit::hold()` disclosure) (rejected: keeping hand-written AES-GCM bullets).

Note: `admin/bench-report` is protected by `.github/CODEOWNERS`, so this PR requires `@kixelated` approval before queueing (`CONTRIBUTING.md#signed-foundations`).

Implementation scope:

1. **Tighten `README.md` first screen, proof overview, and adapter coverage:**
   - Replace `"LLM slop marked ✓ ..."` (`README.md:27`) with plain, defensible engineering language explaining that `✓` proofs are machine-checked by Lean's kernel over audited foundations (publicly maintained with named human reviewers) plus maintainer-signed declarations, while `?` marks proofs resting on unaudited models or unsigned declarations.
   - Surface Rind's core engineering differentiators concisely near the top: pure Rust + checked assembly (zero C compiler / CMake / Go / bindgen toolchain), `no_std` + WASM support, hardware microarchitectural guards (Arm `Dit::hold()` + Intel MCDT awareness), and drop-in adapters.
   - Update the six proof bullets (`Correctness`, `Constant time`, `Memory safety`, `No panics`, `Input validation`, `Zeroing`) so each states its exact scope honestly (including release-ELF drop-zeroing) and links to an accurate overview/coverage/trust-base anchor rather than an unaudited `?` file or an isolated `PanicFree.lean` file.
   - Ensure the `Use Rind` section surfaces all eight published adapters (`rind-ring`, `rind-aws-lc-rs`, `rind-rustls`, `rind-rcgen`, `rind-dimpl`, `rind-jsonwebtoken`, `rind-object-store`, `rind-str0m`) plus `rind-patch` (keeping the concise quick-copy snippets for the primary four that `site/src/lib/landing.ts` quotes, and linking the rest cleanly).
2. **Auto-generate quantitative `README.md` blocks via `admin/bench-report render` / `--check`:**
   - Add marker-delimited generated blocks (verified by `admin/bench-report render --check`):
     - **Proof progress summary:** generated directly from `benchmarks/verified.toml` and `admin/lean_foundations.py` (showing current `✓`, `?`, `◐`, and unproven primitive×CPU cell counts and signed-foundation status honestly, rather than leaving readers to guess why the TLS 1.3 table currently shows mostly `?`).
     - **Benchmark highlights:** replace the drifted hand-written AES-GCM bullets (`README.md:70-77`, whose `~3×`, `~1.7×`, and `≥ 9 KB on Zen 5` figures no longer match `benchmarks/data/*.json` and omit Arrow Lake E-core regressions) with concise data-derived highlights summarizing actual measured wins and notable regressions across the hosts in `benchmarks/data/*.json`.
     - **Conditional BoringSSL footnote:** emit the `boring-sys` note in the comparison block only when at least one host JSON in `benchmarks/data/*.json` actually contains `boringssl` benchmark rows.
     - **Methodology disclosure:** state concisely below the comparison table that `rind-bench` builds with `[profile.bench] lto = "thin"` (matching cross-crate Rust inlining conditions) and link/note Apple Silicon's `Dit::hold()` overhead on small records.
     - **Conditional Build Cost summary:** when `benchmarks/data/build-cost.json` (from [reproducible-build-cost-and-local-bench](/quest/m5/reproducible-build-cost-and-local-bench.md)) is present, render a compact compile-time / binary-size / build-tools comparison block; omit cleanly until populated so this quest lands without blocking on `m5`.
3. **Sync `site/` parser and tests:**
   - Update `site/src/lib/landing.ts`, `site/src/lib/readme.ts`, and `site/src/lib/readme.test.ts` to match the updated `README.md` section structure and markers, keeping all `site/scripts/check.ts` checks green (including zero banned LLM-project names, valid `.md` twins, and valid anchors).
   - Add unit tests in `admin/bench-report-test` covering generated README highlight drift detection, BoringSSL footnote gating (with and without `boringssl` rows), and optional build-cost block rendering.
4. **Verify:** run `admin/bench-report render --check`, `just ci` (`bench`, `bench-test`, `site`, `audit`).

## Related

- [Populate clean-runner build-cost benchmarks and add local benchmark runner](/quest/m5/reproducible-build-cost-and-local-bench.md) - populates `benchmarks/data/build-cost.json` consumed by the README build-cost block
- [Refresh the benchmark report before rind 0.7.0](/quest/m5/bench-report-refresh.md) - refreshes `benchmarks/data/*.json` (including BoringSSL rows)
- [Enforce replay freshness on the site and add a separate constant-time badge](/quest/m1/foundations/replay-freshness-and-ct-badge.md) - coordinates `✓` functional-vs-CT legend wording across `README.md` and `site/`
