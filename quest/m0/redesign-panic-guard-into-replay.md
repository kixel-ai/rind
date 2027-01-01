# [S] Redesign panic-guard into kernel-replay and retire the 16k-line TOML snapshot

## Goal

Shrink [PR #3169](https://github.com/kixel-ai/rind/pull/3169)'s `+18,124`-LOC `panic-guard` footprint and close its confirmed blind spots without weakening hostile-input panic-freedom enforcement:

1. **Retire the monolithic 16,012-line / 854 KB `proofs/panic-guard.toml` raw-`ppExpr` snapshot:** Replace it with a small waiver/exception manifest (holding only `open` sites, untranslated sites, and `[[change]]` reasons) plus compact normalized structural keys/hashes (or sharded per-target files without 313 KB of verbatim `ppExpr` strings) so routine PRs and Lean upgrades stop colliding on one 16k-line file.
2. **Fold `PanicFree`/`WP.spec` claim extraction into `admin/kernel-replay.lean`:** Eliminate the standalone 258-line `admin/panic-guard.lean` second full-`.olean` reload pass (`loadExts := true` + `ppExpr`), extracting the needed claim facts during `kernel-replay` (which already loads every module once).
3. **Unify `admin/panic-lints` and `admin/panic-guard`'s Rust scanners across all panic lints:** Merge the two duplicate Rust attribute scanners (`admin/panic-guard:67-237` vs `admin/panic-lints`) into one shared parser and cover **every** panic lint (`clippy::indexing_slicing`, `clippy::arithmetic_side_effects`, `clippy::unwrap_used`, `clippy::panic`, `clippy::expect_used`, `clippy::unreachable`, `clippy::todo`, `clippy::unimplemented`, `clippy::string_slice`, `clippy::restriction`), closing the bypass where `#[expect(clippy::unwrap_used)]` or `#[expect(clippy::panic)]` passes `panic-guard` today (`admin/panic-guard:63`).
4. **Close the `rind/src/low/` blanket exemption and strengthen vacuous-premise checks:** Stop unconditionally exempting new `#[expect]` sites in untranslated `rind/src/low/**` files (`admin/panic-guard:811, 815, 825`) so new sites require explicit waiver/ratchet tracking, and strengthen `False`/vacuous-premise rejection beyond literal `isConstOf ``False` (`admin/panic-guard.lean:56-73, 103`).

Non-goals: loosening any existing `PanicFree` theorem or ratchet invariant, duplicating the 12 chosen-salt RSA PSS `WP.spec` restatement in [fix-panic-guard-do-block-claims](/quest/m0/fix-panic-guard-do-block-claims.md), or weakening `admin/panic-lints` module-level `#![allow]` checks in [fix-false-green-zeroing-panic-and-ct-gates](/quest/m0/fix-false-green-zeroing-panic-and-ct-gates.md).

## Plan

Decided 2027-01-01 (Maintainer, `/quest-plan` 35h PR audit): ✅ redesign [PR #3169](https://github.com/kixel-ai/rind/pull/3169) in place—shrinking `proofs/panic-guard.toml` to exceptions/waivers + compact structural keys without raw `ppExpr`, folding claim extraction into `admin/kernel-replay.lean`, and unifying `admin/panic-lints` + `admin/panic-guard` across all panic lints—rather than reverting `#3169` outright or keeping its 16k-line `ppExpr` snapshot architecture (rejected: keeping `#3169`'s monolithic TOML and patching only its immediate gaps; reverting `#3169` now and re-implementing from scratch).

Implementation steps:

1. **Fold claim extraction into `admin/kernel-replay.lean`:**
   - Emit compact structural `PanicFree` / `WP.spec` / `WP.dspec` claim records (function name, target, normalized fixed-arg/premise fingerprint—no raw `ppExpr` strings, no `loadExts := true` extra pass) from `admin/kernel-replay.lean` (or a shared replay helper running in the same `.olean` load) and delete `admin/panic-guard.lean` + `admin/panic-guard-fixture.lean` (moving its negative fixtures into `kernel-replay`'s fixture suite).
   - Strengthen vacuous/divergent premise rejection beyond literal `isConstOf ``False`.
2. **Shrink `proofs/panic-guard.toml`:**
   - Keep only the small tracked waiver/exception set (`open` sites, untranslated baseline sites, `[[change]]` justifications) plus compact structural claim hashes/summaries so the committed file shrinks by an order of magnitude and never churns on Lean pretty-printer or binder-name changes.
3. **Unify the Rust attribute scanner and close coverage holes:**
   - Share one Rust lexer/attribute parser between `admin/panic-lints` and `admin/panic-guard` (coordinating with [PR #3281](https://github.com/kixel-ai/rind/pull/3281) and [PR #3286](https://github.com/kixel-ai/rind/pull/3286)).
   - Extend `admin/panic-guard:63` to all panic lints (`unwrap_used`, `panic`, `expect_used`, `unreachable`, `todo`, `unimplemented`, `string_slice`, `indexing_slicing`, `arithmetic_side_effects`, `restriction`), and remove the blanket exemption for new untranslated `rind/src/low/` `#[expect]` sites (`admin/panic-guard:811, 815, 825`).
   - Add negative tests proving `#[expect(clippy::unwrap_used)]`, `#[expect(clippy::panic)]`, a new untranslated `rind/src/low/` `#[expect]`, and a vacuous premise all fail closed (`AGENTS.md`).
4. **Verify:**
   - Record before/after LOC (`proofs/panic-guard.toml` and `admin/panic-*`) and wall time in the PR body.
   - Run `admin/panic-guard-test`, `admin/panic-guard check`, `admin/panic-lints`, `just prove lean --changed`, and `just ci`.

## Hosts

- linux - runs `admin/kernel-replay.lean`, `admin/panic-guard`, and `just ci`

## Related

- [Restate chosen-salt RSA PSS PanicFree claims via WP.spec and remove panic-guard do-block special cases](/quest/m0/fix-panic-guard-do-block-claims.md) - sibling `panic-guard` fix removing `Aeneas.Std.bind` special cases
- [Close false-green holes in zeroing tests, panic-lints, and constant-time gates](/quest/m0/fix-false-green-zeroing-panic-and-ct-gates.md) - sibling `admin/panic-lints` hardening ([PR #3281](https://github.com/kixel-ai/rind/pull/3281), [PR #3286](https://github.com/kixel-ai/rind/pull/3286))
- [Consolidate and shrink the 118k-LOC admin/ verification tooling tree](/quest/m0/scope-diet/prune-admin-tooling.md) - shares the goal of retiring duplicate `admin/` Rust parsers
- [Total hostile-input panic-freedom is machine-checked in Lean](/quest/m2/tcb/panic-freedom/README.md) - parent panic-freedom epic
