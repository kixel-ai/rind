# [XS] Add armv7 AES-GCM entries to benchmarks/verified.toml

## Goal

Add the armv7 AES-GCM entry (`arch = "armv7"`, no `cpu` filter) to `benchmarks/verified.toml` under its current functional-correctness rubric once PR [#1647](https://github.com/kixel-ai/rind/pull/1647) lands, re-rendering `BENCHMARKS.md` and keeping portable AES-GCM's missing constant-time proof tracked separately.

## Plan

Decided 2026-12-07 (maintainer, `/quest-import`): ✅ apply `benchmarks/verified.toml`'s functional-correctness rubric (PR [#1635](https://github.com/kixel-ai/rind/pull/1635) / [#1571](https://github.com/kixel-ai/rind/issues/1571)) rather than holding armv7 AES-GCM cells until portable AES-GCM also has a constant-time proof (rejected: keeping the older rule from `neon-aes-gcm-lean.md:16`).

- Once `neon-aes-gcm-lean.md` (PR [#1647](https://github.com/kixel-ai/rind/pull/1647), which deletes that quest file) merges, `aes_gcm_new_spec` covers all three armv7 AES-GCM dispatch paths functionally: crypto extension, NEON, and portable, while portable's `aes_nohw` and `ghash_nohw` still lack constant-time proofs (covered by ctgrind).
- `admin/bench-report` defines no armv7 CPU features (`"armv7": set()`, rejecting even negated predicates like `!neon`), so use an unqualified `arch = "armv7"` entry without a `cpu` filter once all three dispatch paths for the armv7 AES-GCM operations are functionally proven. Name only operations whose complete timed behavior earns `✓`, describe all three paths in `proof`, and state portable's missing constant-time proof explicitly in `proofs/README.md` / `verified.toml` proof text without treating constant-time proof work as done.
- Run `admin/bench-report render` and verify `just ci` passes.

## Required

- [NEON AES-GCM Lean composition](/quest/m5/verified-armv7/neon-aes-gcm-lean.md) - lands the armv7 NEON AES-GCM functional proof

## Closes

- [#1657](https://github.com/kixel-ai/rind/issues/1657)
