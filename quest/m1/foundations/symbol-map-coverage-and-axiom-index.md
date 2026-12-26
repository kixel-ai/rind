# [M] Render clickable Rust-to-Lean symbol map, full coverage matrix, and axiom index via CLI and site

## Goal

Give external auditors three machine-generated, cross-linked inspection views—rendered on demand via CLI (`admin/ledger` and `admin/bench-report`) and published as HTML + `.md` twins on `rind.kixel.me`, with **zero** new committed generated Markdown files in git:

1. **Rust↔Lean↔assembly symbol map:** trace each verified Rust entry point and assembly routine across its Rust source, Lean theorem, `admin/prove-bytes`/`admin/apple-bytes` object-byte check, constant-time proof/check, and release-ELF drop-zeroing check.
2. **Full multi-property coverage matrix:** extend visibility beyond `✓`-only pages to cover `?`, `◐`, and unproven entries across functional correctness (with exact foundation blockers), Rust panic-freedom, constant-time status, object-byte check, and release-ELF drop-zeroing.
3. **Annotated axiom provenance index:** map every non-standard axiom in `proofs/allowed-axioms.jsonl` to its foundation classification (`audited upstream`, `signed human-reviewed`, `awaiting review`, or `unaudited`), upstream pin or signature status, and the exact benchmark operations transitively depending on it.

Non-goals: committing generated Markdown snapshots in git, duplicating per-`✓` verbatim-source audit pages ([checkmark-audit-pages](/quest/m1/foundations/checkmark-audit-pages.md)), signing `HUMAN_REVIEWED_FOUNDATIONS` entries, or naming LLM-generated proof projects on public `rind.kixel.me` pages (`AGENTS.md`, `site/scripts/check.ts`).

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` positioning/DX audit): ✅ render the symbol map, full multi-property coverage matrix, and annotated axiom provenance index via CLI (`admin/ledger` / `admin/bench-report`) and live `rind.kixel.me` HTML + `.md` twins only, with zero new committed generated Markdown in git—aligning with [shard-lean-proofs-and-decouple-derived-docs](/quest/m0/proof-ergonomics/shard-lean-proofs-and-decouple-derived-docs.md)'s decision to un-commit `proofs/ledger/*.md` (rejected: committing generated Markdown snapshots in git).

Note: `admin/ledger` and `admin/bench-report` are protected by `.github/CODEOWNERS`, so this PR requires `@kixelated` approval before queueing (`CONTRIBUTING.md#signed-foundations`). Read the sharded layouts (`benchmarks/lean-proofs/`, `benchmarks/verified/*.toml`, `proofs/allowed-axioms.d/`, `admin/foundations.d/`) if [shard-lean-proofs-and-decouple-derived-docs](/quest/m0/proof-ergonomics/shard-lean-proofs-and-decouple-derived-docs.md) or [shard-verified-foundations-and-inline-quotes](/quest/m0/proof-ergonomics/shard-verified-foundations-and-inline-quotes.md) has already landed in `m0`.

Implementation scope:

1. **Rust↔Lean↔assembly symbol map (`admin/ledger symbols` + site route + `.md` twin):**
   - Join existing authoritative sources—`admin/prove-bytes` / `admin/apple-bytes` routine inventories, Aeneas-translated Rust entry points, `benchmarks/verified.toml` theorem records, CT check inventories (`admin/ctgrind` / `admin/ct-sde` / `admin/ct-qemu` / `admin/ct-binsec` / Lean CT), and `admin/prove zeroing` drop-glue targets—into one machine-generated index.
   - Expose both a terminal/Markdown CLI command (`admin/ledger symbols [--json|--md]`) and a JSON export consumed by `site/` to render a clickable symbol-map page and its `.md` twin (`site/src/pages/[...twin].md.ts`, registered in `site/src/lib/pages.ts` and `site/inputs.txt`).
2. **Full multi-property coverage matrix (`admin/bench-report coverage` + `/verified` + `.md` twin):**
   - Extend `admin/bench-report render --site` and add `admin/bench-report coverage [--json|--md]` so auditors can inspect **every** operation × architecture (`✓`, `?`, `◐`, and unproven—complementing [checkmark-audit-pages](/quest/m1/foundations/checkmark-audit-pages.md), which scopes verbatim audit pages to `✓` only) across five explicit dimensions:
     - Functional correctness (`✓`/`?`/`◐`/`-` plus the exact blocking foundation categories for `?`/`◐`),
     - Rust panic-freedom (Lean `PanicFree` proof vs clippy/test guard),
     - Constant-time status (coordinating with [replay-freshness-and-ct-badge](/quest/m1/foundations/replay-freshness-and-ct-badge.md)'s CT column/badge),
     - Object-byte check (`prove-bytes` Linux ELF / `apple-bytes` macOS Mach-O / unverified Windows PE),
     - Release-ELF drop-zeroing coverage (`admin/prove zeroing`).
3. **Annotated axiom provenance index (`admin/ledger axioms` + site view + `.md` twin):**
   - Project `proofs/allowed-axioms.jsonl`, `admin/lean_foundations.py`, and the compiled Lean dependency manifest (`benchmarks/lean-proofs.json` or sharded `benchmarks/lean-proofs/`) into one cross-linked table listing every non-standard axiom's Lean declaration, foundation category (`audited upstream`, `signed human-reviewed`, `awaiting review`, `unaudited`), pin/review status, and exact dependent benchmark operations.
   - Surface via `admin/ledger axioms [--json|--md]` and a filterable view on `rind.kixel.me` (under `/rigor` or a dedicated `/axioms` route with its `.md` twin).
4. **Site marketing-rule compliance and zero committed generated Markdown:**
   - Keep zero generated Markdown reports committed in git; all site pages build dynamically from structured JSON exports at site-build time.
   - Enforce `AGENTS.md`'s marketing rule on every public `site/dist/**/*.{html,md}` page: while the CLI (`admin/ledger`) may display full internal repo paths and technical provenance, the public website views must never leak banned LLM-generated project names (`verified-garbage`, `BAIF`, `Beneficial AI`), instead classifying vendored/unaudited models cleanly as Rind-owned unaudited models or external unaudited proofs so `site/scripts/check.ts` passes with zero page exemptions.
5. **Verify:**
   - Add unit tests in `admin/ledger-test`, `admin/bench-report-test`, and `site/src/lib/` verifying symbol-map join completeness, `?`/`◐` blocker rendering, axiom-to-operation back-links, `site/inputs.txt` coverage, `.md` twins, and zero banned names in `site/dist/`.
   - Run `just ci` (`ledger`, `ledger-test`, `bench`, `bench-test`, `site`, `audit`).

## Related

- [Shard benchmarks/lean-proofs.json and decouple committed ledger and benchmark markdown](/quest/m0/proof-ergonomics/shard-lean-proofs-and-decouple-derived-docs.md) - shards `benchmarks/lean-proofs.json` and adds `admin/ledger render --site` in `m0`
- [Shard verified.toml and foundation registries and inline hand-model quotes](/quest/m0/proof-ergonomics/shard-verified-foundations-and-inline-quotes.md) - shards `benchmarks/verified.toml`, `proofs/allowed-axioms.jsonl`, and `admin/lean_foundations.py` tables in `m0`
- [Fix non-x86_64 verified.toml proof links and diagram the TCB pipeline](/quest/m1/foundations/verified-toml-links-and-tcb-diagram.md) - fixes underlying target links and diagrams the TCB pipeline
- [Generate readable per-✓ audit pages on the website](/quest/m1/foundations/checkmark-audit-pages.md) - owns verbatim-source audit pages for `✓` entries
- [Enforce replay freshness on the site and add a separate constant-time badge](/quest/m1/foundations/replay-freshness-and-ct-badge.md) - owns the structured CT badge and scheduled-replay freshness state
- [Single-source AUDITED_FOUNDATIONS and ratchet AWAITING_HUMAN_REVIEW](/quest/m0/prose-diet/foundation-single-source-and-ratchet.md) - single-sources upstream foundation metadata read by the axiom index
- [Encode repository hygiene, license, and marketing rules mechanically](/quest/m0/prose-diet/repo-hygiene-lints.md) - enforces the full-site marketing ban in `site/scripts/check.ts`
