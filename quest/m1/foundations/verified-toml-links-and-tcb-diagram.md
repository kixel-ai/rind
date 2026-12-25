# [S] Fix non-x86_64 verified.toml proof links and diagram the TCB pipeline

## Goal

Eliminate misleading target proof links across every status (`✓`, `?`, `◐`) in `benchmarks/verified.toml`, enforce link and historical-pin accuracy in CI, and give external auditors one compact static TCB pipeline diagram in `docs/audit/overview.md` distinguishing machine-checked steps from trusted inputs.

Non-goals: committing new generated Markdown ledger/coverage snapshots in git (rendered via CLI and `rind.kixel.me` in [symbol-map-coverage-and-axiom-index](/quest/m1/foundations/symbol-map-coverage-and-axiom-index.md)), adding single-commit replay metadata to `benchmarks/lean-proofs.json` (which scoped `--changed` PRs and theorem-by-theorem merges update incrementally; live full-replay freshness lives in site build metadata via [replay-freshness-and-ct-badge](/quest/m1/foundations/replay-freshness-and-ct-badge.md)), signing `HUMAN_REVIEWED_FOUNDATIONS` entries, or altering which entries earn `✓`.

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` positioning/DX audit): ✅ add one compact static TCB pipeline diagram in `docs/audit/overview.md` and keep all generated verification views out of git (CLI + live `rind.kixel.me` HTML and `.md` twins only, aligning with [shard-lean-proofs-and-decouple-derived-docs](/quest/m0/proof-ergonomics/shard-lean-proofs-and-decouple-derived-docs.md)'s un-committing of `proofs/ledger/*.md`; rejected: committing generated Markdown snapshots in git).

Note: `benchmarks/verified.toml` (or `benchmarks/verified/*.toml` once [shard-verified-foundations-and-inline-quotes](/quest/m0/proof-ergonomics/shard-verified-foundations-and-inline-quotes.md) lands), `admin/bench-report`, and `admin/ledger` are protected by `.github/CODEOWNERS`, so this PR requires `@kixelated` approval before queueing (`CONTRIBUTING.md#signed-foundations`). Coordinate with [isolate-generated-lean-and-copies-manifest](/quest/m0/proof-ergonomics/isolate-generated-lean-and-copies-manifest.md) if `proofs/copies.toml` has already replaced `admin/lean-copies` template copying.

Implementation scope:

1. **Fix all 53 non-`x86_64` `/Rind/X86_64/` links in `benchmarks/verified.toml`:**
   - Replace the 53 non-`x86_64` entries in `benchmarks/verified.toml` that currently link to `proofs/Rind/X86_64/*.lean` templates (covering the 3 `full` entries — `aarch64` `x25519-ecdh`, `aarch64` `sha3-256/*`/`sha3-512/*`, and `portable` `sha3-256/*`/`sha3-512/*` — plus all 50 `assumed`/`partial` entries across `aarch64`, `armv7`, and `portable`) with accurate target module paths or explicit generated-copy provenance (pointing to the real target module under `proofs/Rind/{Aarch64,Arm,Portable}/` or, where `admin/lean-copies` / `proofs/copies.toml` generates a copy at build time, recording both the target module name and the template/copy rule cleanly without mislabeling an aarch64/armv7/portable proof as `X86_64`).
   - Preserve intentional historical commit pins on superseded pre-`since` entries such as `benchmarks/verified.toml:1584` (`8d9629f809f3b47edd6b14b6b7ee702439ead815`, still matched by pre-`c36bd9a8` snapshots in `benchmarks/data/tiers.json`), rather than pointing historical descriptions at `blob/main/`.
2. **Mechanical link and historical-pin validation (`admin/bench-report` / `admin/ledger`):**
   - Add validation across **all** `[[verified]]` statuses (`full`, `assumed`, `partial` — complementing [checkmark-audit-pages](/quest/m1/foundations/checkmark-audit-pages.md)'s `✓`-only site test) rejecting:
     - any non-`x86_64` entry linking to `/proofs/Rind/X86_64/` without an explicit target-copy/shared-template annotation;
     - any live/latest `kixel-ai/rind/blob/<40-hex-sha>/` link that is not a documented historical predecessor (i.e. lacking a matching successor entry with `since` covering the same operations/arch, while allowing legitimate historical pins like `benchmarks/verified.toml:1584`).
   - Add regression tests in `admin/bench-report-test` covering both checks (including accepting a historical predecessor pin with a `since` successor and rejecting an unannotated SHA pin on a current entry).
3. **Compact static TCB pipeline diagram (`docs/audit/overview.md`):**
   - Add one clean, static pipeline diagram in `docs/audit/overview.md` tracing the exact chain from Rust/assembly source to a `✓` verdict, clearly separating:
     - **Machine-checked steps:** Aeneas/Charon translation check, Lean kernel check (plus `nanoda`/`con-leche` independent rechecks), upstream HOL Light replay, `admin/prove-bytes` / `admin/apple-bytes` ELF & Mach-O object-byte verification, and `admin/prove zeroing` release-ELF drop-glue check.
     - **Trusted inputs & explicit scope boundaries:** audited upstream foundations (`admin/lean_foundations.py`, pinned via `proofs/lean-toolchain`, `proofs/lake-manifest.json`, and `flake.lock`), maintainer-signed `HUMAN_REVIEWED_FOUNDATIONS`, compiler/assembler assumptions outside byte-checked routines, and explicit platform exclusions (Windows PE/COFF not byte-checked).
4. **Verify:** run `just ci` (`bench`, `bench-test`, `ledger`, `ledger-test`, `audit`, `site`).

## Related

- [Shard verified.toml and foundation registries and inline hand-model quotes](/quest/m0/proof-ergonomics/shard-verified-foundations-and-inline-quotes.md) - shards `benchmarks/verified.toml` into `benchmarks/verified/*.toml` in `m0`
- [Isolate generated Lean files in proofs/.generated/ and replace sed copy hacks with copies.toml](/quest/m0/proof-ergonomics/isolate-generated-lean-and-copies-manifest.md) - moves cross-target template rules into `proofs/copies.toml` in `m0`
- [Render clickable Rust-to-Lean symbol map, full coverage matrix, and axiom index via CLI and site](/quest/m1/foundations/symbol-map-coverage-and-axiom-index.md) - consumes accurate target links in CLI and site audit views
- [Generate readable per-✓ audit pages on the website](/quest/m1/foundations/checkmark-audit-pages.md) - renders per-`✓` verbatim-source audit pages using target-accurate theorem links
- [Enforce replay freshness on the site and add a separate constant-time badge](/quest/m1/foundations/replay-freshness-and-ct-badge.md) - displays live full-replay commit SHA and scheduled-run freshness on `rind.kixel.me`
- [Single-source AUDITED_FOUNDATIONS and ratchet AWAITING_HUMAN_REVIEW](/quest/m0/prose-diet/foundation-single-source-and-ratchet.md) - single-sources upstream foundation pins referenced by the TCB overview
