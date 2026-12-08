# [M] Automated attribute-parsing guard checks translated clippy panic-expects against Lean PanicFree statements

## Goal

`admin/ledger` (and `admin/prove`) parses Rust attributes across `rind/src/` (handling multi-line and multi-lint `#[expect(...)]` attributes covering all ~710 `indexing_slicing` and `arithmetic_side_effects` sites, ~367 in `mid`/`high`), maps every covered site to a manifest entry whose Lean theorem is type-checked by Lean against the exact `PanicFree` statement (`∀ ..., ∀ e, <fn> ... ≠ .fail e`) for that function's full input domain, and fails CI whenever any new unchecked panic-lint `expect` is added to a translated module (ratcheting an explicit baseline allowlist for yet-undischarged translated sites and untranslated `low/` wrappers).

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`): ✅ add an automated CI guard mapping translated `#[expect(clippy::indexing_slicing | arithmetic_side_effects)]` sites to Lean panic-freedom theorems so unchecked bounds arguments cannot silently drift (rejected: proving parsers/entry points without mechanically tracking the clippy-expect sites; dropping).

- **Real attribute parsing (never single-line grep):** Roughly 90% of the ~710 `indexing_slicing` / `arithmetic_side_effects` expect attributes across 154 files in `rind/src/` are multi-line or multi-lint (`#[expect(clippy::arithmetic_side_effects, clippy::indexing_slicing, reason = "...")]`), including `mid/mlkem.rs` (~47), `mid/mldsa.rs` (~36), `mid/slhdsa.rs` (~25), `mid/argon2.rs`, and `mid/half_size.rs`. Parse attributes with a proper Rust attribute parser (for example a small `syn`-based tool under `admin/` or a multi-line token-aware parser tested against multi-line and nested fixtures) so zero expect sites can be skipped.
- **Lean statement type-checking (not name-only checks):** Generate or check a Lean verification file (`proofs/Rind/<Arch>/PanicGuard.lean`) that explicitly checks every manifest entry against the expected `PanicFree` type (`∀ ..., ∀ e, <translated_fn> ... ≠ .fail e` over the function's full translated input domain, with zero extra non-pinned axioms). A weakened theorem covering only valid inputs then fails Lean type-checking even if its name and axiom set stay unchanged.
- **Baseline ratchet:** Record every site already covered by `/quest/m4/verified/panic-freedom/parsers-and-entries.md` in the theorem manifest, put untranslated `low/` assembly/intrinsic wrappers in an audited `low/` allowlist, and place remaining undischarged translated `mid`/`high` sites in a shrinking baseline file (failing CI on any added or stale entry) for `/quest/m4/verified/panic-freedom/discharge-expects.md` to burn down to zero.

## Required

- [Public hostile-input parsers and verification/decapsulation entry points are proven panic-free in Lean](/quest/m4/verified/panic-freedom/parsers-and-entries.md) - establishes the shared `PanicFree` predicate and covers the public hostile-input surface
