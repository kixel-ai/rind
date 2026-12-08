# [M] Automated guard maps every translated clippy panic-expect to a Lean panic-freedom theorem

## Goal

`admin/ledger` (and `admin/prove`) mechanically scans `rind/src/` for every `#[expect(clippy::indexing_slicing)]` and `#[expect(clippy::arithmetic_side_effects)]` annotation in Aeneas-translated modules, maps each site to a pinned Lean panic-freedom theorem in `proofs/Rind/` (discharging every remaining translated site among the 57 current annotations), and fails CI whenever a new unchecked panic-lint `expect` is added to a translated module without a corresponding theorem or explicit allowlist reason.

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`): ✅ add an automated CI guard mapping every translated `#[expect(clippy::indexing_slicing | arithmetic_side_effects)]` site to a pinned Lean panic-freedom theorem and discharge remaining translated sites so unchecked bounds arguments cannot silently drift (rejected: proving parsers/entry points without mechanically tracking the 57 clippy-expect sites; dropping).

- **Inventory and manifest:** Scan `rind/src/` in `admin/ledger` (or a sibling check run in `just ci` and `admin/prove`) to locate every `#[expect(clippy::indexing_slicing)]` and `#[expect(clippy::arithmetic_side_effects)]` (and `unwrap_used` if present in `mid`/`high`). Require each site in a translated module to appear in a machine-checked manifest linking `(file, item)` to a pinned Lean theorem name verified to exist in `Rind/<Arch>/Axioms.lean` with no `sorry` or extra axioms.
- **Discharge remaining translated sites:** Prove panic-freedom for every translated internal helper carrying one of those annotations not already covered by `/quest/m4/verified/panic-freedom/parsers-and-entries.md` (for example, `mid/half_size.rs`, `mid/p256.rs`/`p384.rs`/`p521.rs`, `mid/mldsa.rs`, `mid/slhdsa.rs`, `mid/argon2.rs`), leaving only untranslated `low/` assembly/intrinsic wrappers in an explicit, audited allowlist (failing CI on stale allowlist entries).
- **Docs:** Update `AUDIT.md` and `proofs/README.md` to document that `AGENTS.md`'s panic-freedom rule is machine-checked across translated Rust rather than relying on unchecked `reason = "..."` strings.

## Required

- [Public hostile-input parsers and verification/decapsulation entry points are proven panic-free in Lean](/quest/m4/verified/panic-freedom/parsers-and-entries.md) - establishes the shared `PanicFree` predicate and covers the public hostile-input surface
