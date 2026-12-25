# [S] Single-source AUDITED_FOUNDATIONS and ratchet AWAITING_HUMAN_REVIEW

## Goal

Define `AUDITED_FOUNDATIONS` once in `.github/CODEOWNERS`-protected `admin/lean_foundations.py` (rendering `proofs/docs/trust-base.md`'s upstream-foundations table via `admin/ledger fix`, removing duplicated foundation lists and stale `Neon` citations from `benchmarks/verified.toml`, and trimming stale corpus counts from `proofs/Foundations/Isa/README.md`), and add a monotone-shrink check in `admin/ledger` that fails CI whenever a branch adds any theorem to `AWAITING_HUMAN_REVIEW`.

Non-goals: adding or modifying any `HUMAN_REVIEWED_FOUNDATIONS` signature, retiring `AWAITING_HUMAN_REVIEW` entries ([maintainer-review-current-checkmarks](/quest/m1/foundations/maintainer-review-current-checkmarks.md)), or changing which external projects qualify as audited foundations (PR [#2719](https://github.com/kixel-ai/rind/pull/2719) owns Sail/ArmPilot wording).

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` prose-diet audit): ✅ single-source `AUDITED_FOUNDATIONS` in `admin/lean_foundations.py` → `admin/ledger fix` and enforce a monotone-shrink diff ratchet on `AWAITING_HUMAN_REVIEW` (rejected: leaving foundation lists hand-copied across 4 files; relying on prose to forbid extending `AWAITING_HUMAN_REVIEW`).

Note: this quest edits `.github/CODEOWNERS`-owned files (`admin/lean_foundations.py`, `admin/ledger`, `benchmarks/verified.toml`, and `proofs/Foundations/Isa/README.md`), so its PR requires `@kixelated` approval before queueing (`CONTRIBUTING.md#signed-foundations`). Isolated from non-CODEOWNERS lints and proof-doc pruning so the rest of `prose-diet` lands without extra approval gates.

Implementation scope:

1. **Single-source `AUDITED_FOUNDATIONS` and trim CODEOWNERS-owned prose counts:**
   - Add a structured `AUDITED_FOUNDATIONS` tuple in `admin/lean_foundations.py` listing each accepted external foundation (name, owner, pin source/key, scope/caveat note—preserving exact current policy or reconciling cleanly with PR [#2719](https://github.com/kixel-ai/rind/pull/2719) if merged).
   - Add an `admin/ledger fix` and extend `admin/ledger check` to render and verify a marker-delimited table in `proofs/docs/trust-base.md` (`<!-- admin/ledger foundations: begin/end -->`), pulling pinned SHAs from the authoritative pin files (`proofs/lean-toolchain`, `proofs/lake-manifest.json`, `proofs/lakefile.toml`, `flake.nix`, and `admin/audit`'s `PINS`) rather than hand-copied SHAs or point-in-time PR-review snapshots.
   - Trim the duplicated foundation list and stale `Neon` hand-model example from `benchmarks/verified.toml`'s header comment (or `benchmarks/verified/` if [shard-verified-foundations-and-inline-quotes](/quest/m0/proof-ergonomics/shard-verified-foundations-and-inline-quotes.md) has already sharded it), pointing to `admin/lean_foundations.py` and `proofs/docs/trust-base.md`.
   - Trim the stale hardcoded instruction/encoding counts in `proofs/Foundations/Isa/README.md` (the `"24 of the 101 x86_64 functions ... 6,015 instructions"` and `"893,359 of 986,130 instructions ... 175,096 rows"` corpus tallies) while keeping the architecture and contract prose.
2. **Monotone-shrink ratchet on `AWAITING_HUMAN_REVIEW`:**
   - Add a base-diff check in `admin/ledger` (using `QUEST_BASE` / `sh/changed.sh --merge-base` when available, gracefully skipping only when no base ref exists or `admin/lean_foundations.py` is unchanged from base): load base's `AWAITING_HUMAN_REVIEW` via `git show <base>:admin/lean_foundations.py` (AST-parsed, never executed) and fail loudly if `HEAD - BASE` is non-empty (`AWAITING_HUMAN_REVIEW` may only shrink, never grow).
   - Add unit tests in `admin/ledger-test` covering both table rendering/drift and rejecting an added `AWAITING_HUMAN_REVIEW` theorem while allowing removals.
3. **Verify:** run `just ci` (`ledger`, `ledger-test`, `bench`, `bench-test`, `audit`, `site`).

## Related

- [Slim root agent prose and fix verified stale doc claims](/quest/m0/prose-diet/core-prose-and-stale-fixes.md) - removes `AGENTS.md`'s copy of the foundation list and `Neon`
- [Shard verified.toml and foundation registries and inline hand-model quotes](/quest/m0/proof-ergonomics/shard-verified-foundations-and-inline-quotes.md) - also edits `admin/lean_foundations.py` and shards `benchmarks/verified.toml` under `CODEOWNERS` (can land in either order)
- [Maintainer reviews and hash-pins the foundations of today's live checkmarks](/quest/m1/foundations/maintainer-review-current-checkmarks.md) - eventually empties and removes `AWAITING_HUMAN_REVIEW` and enables CODEOWNERS branch protection
