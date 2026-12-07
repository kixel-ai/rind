# [XS] Add armv7 AES-GCM entries to benchmarks/verified.toml

## Goal

Add the per-tier armv7 AES-GCM rows (`aes`+`pmull`, `neon`+`!aes`, and `!neon`) to `benchmarks/verified.toml` under its current functional-correctness rubric once PR [#1647](https://github.com/kixel-ai/rind/pull/1647) lands, re-rendering `BENCHMARKS.md` and keeping portable AES-GCM's missing constant-time proof tracked separately.

## Plan

Decided 2026-12-07 (maintainer, `/quest-import`): ✅ apply `benchmarks/verified.toml`'s functional-correctness rubric (PR [#1635](https://github.com/kixel-ai/rind/pull/1635) / [#1571](https://github.com/kixel-ai/rind/issues/1571)) rather than holding armv7 AES-GCM cells until portable AES-GCM also has a constant-time proof (rejected: keeping the older rule from `neon-aes-gcm-lean.md:16`).

- Once `neon-aes-gcm-lean.md` (PR [#1647](https://github.com/kixel-ai/rind/pull/1647)) merges, `aes_gcm_new_spec` covers all three armv7 AES-GCM tiers functionally: crypto extension (`aes`, `pmull`), NEON (`neon`, `!aes`), and portable (`!neon`), while portable's `aes_nohw` and `ghash_nohw` still lack constant-time proofs (covered by ctgrind).
- Map each armv7 AES-GCM benchmark operation and dispatched CPU tier explicitly to its Lean theorem in `benchmarks/verified.toml` (marking only rows whose complete timed behavior earns `✓`, and noting portable's missing constant-time proof clearly in `proofs/README.md` / `verified.toml` proof text without treating constant-time proof work as done).
- Run `admin/bench-report render` and verify `just ci` passes.

## Required

- [NEON AES-GCM Lean composition](/quest/m5/verified-armv7/neon-aes-gcm-lean.md) - lands the armv7 NEON AES-GCM functional proof

## Closes

- [#1657](https://github.com/kixel-ai/rind/issues/1657)
