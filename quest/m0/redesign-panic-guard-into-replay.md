# [S] Redesign panic-guard into kernel-replay and retire the 16k-line TOML snapshot

## Goal

Shrink [PR #3169](https://github.com/kixel-ai/rind/pull/3169)'s `+18,124`-LOC `panic-guard` footprint and close its confirmed blind spots without weakening hostile-input panic-freedom enforcement:

1. **Retire the monolithic 16,012-line / 854 KB `proofs/panic-guard.toml` raw-`ppExpr` snapshot:** Replace it with a small waiver/exception manifest (holding only `open` sites, untranslated sites, and `[[change]]` reasons) plus compact normalized structural keys/hashes (or sharded per-target files without 313 KB of verbatim `ppExpr` strings) so routine PRs and Lean upgrades stop colliding on one 16k-line file.
2. **Fold `PanicFree`/`WP.spec` claim extraction into `admin/kernel-replay.lean`:** Eliminate the standalone 258-line `admin/panic-guard.lean` second full-`.olean` reload pass (`loadExts := true` + `ppExpr`), extracting the needed claim facts during `kernel-replay` (which already loads every module once).
3. **Cover every panic lint in `admin/panic-guard`:** it reads only `clippy::indexing_slicing` and `clippy::arithmetic_side_effects` (`LINTS`), so `#[expect(clippy::unwrap_used)]` or `#[expect(clippy::panic)]` passes it. Cover `expect_used`, `unreachable`, `todo`, `unimplemented`, and `string_slice` too, and audit or explicitly ratchet `assert!`/`assert_eq!` in production code. `admin/panic-lints` already shares its tokenizer, `admin/rust_tokens.py`.
4. **Close the `rind/src/low/` blanket exemption and strengthen vacuous-premise checks:** Stop unconditionally exempting new `#[expect]` sites in untranslated `rind/src/low/**` files (`weaker` in `admin/panic-guard`) so new sites require explicit waiver/ratchet tracking, and strengthen `False`/vacuous-premise rejection beyond literal `isConstOf ``False` (`admin/panic-guard.lean:56-73, 103`).

Non-goals: loosening any existing `PanicFree` theorem or ratchet invariant, undoing the `WP.spec` restatement of the 12 chosen-salt RSA PSS claims ([#3303](https://github.com/kixel-ai/rind/issues/3303)), or weakening `admin/panic-lints` module-level `#![allow]` checks in fix-false-green-zeroing-panic-and-ct-gates.

## Plan

Decided 2027-01-01 (Maintainer, `/quest-plan` 35h PR audit): ✅ redesign [PR #3169](https://github.com/kixel-ai/rind/pull/3169) in place—shrinking `proofs/panic-guard.toml` to exceptions/waivers + compact structural keys without raw `ppExpr`, folding claim extraction into `admin/kernel-replay.lean`, and unifying `admin/panic-lints` + `admin/panic-guard` across all panic lints—rather than reverting `#3169` outright or keeping its 16k-line `ppExpr` snapshot architecture (rejected: keeping `#3169`'s monolithic TOML and patching only its immediate gaps; reverting `#3169` now and re-implementing from scratch).

Amended 2027-01-02 (Orchestrator, `/quest-plan` 23-PR audit): ✅ move `admin/panic-guard:67-237`'s existing Rust tokenizer (`tokens`/`closing`/`arguments`/`expects`) into one shared Python module and rebuild `admin/panic-lints` on it (keeping `structure-source` build-free) to close the five verified `admin/panic-lints` regex bypasses (`impl`/`trait`/`macro_rules!` `#[allow]`, nested `[]` before `mod`, `cfg_attr(false, path = "fiat/...")`, `r#clippy::panic`, and nested block comments) and cover or explicitly ratchet `assert!`/`assert_eq!` (rejected: continuing to patch `admin/panic-lints` regexes piecemeal; introducing a compiled `proc-macro2`/`syn` binary into `structure-source`).

Implementation steps:

1. **Fold claim extraction into `admin/kernel-replay.lean`:**
   - Emit compact structural `PanicFree` / `WP.spec` / `WP.dspec` claim records (function name, target, normalized fixed-arg/premise fingerprint—no raw `ppExpr` strings, no `loadExts := true` extra pass) from `admin/kernel-replay.lean` (or a shared replay helper running in the same `.olean` load) and delete `admin/panic-guard.lean` + `admin/panic-guard-fixture.lean` (moving its negative fixtures into `kernel-replay`'s fixture suite).
   - Strengthen vacuous/divergent premise rejection beyond literal `isConstOf ``False`.
2. **Shrink `proofs/panic-guard.toml`:**
   - Keep only the small tracked waiver/exception set (`open` sites, untranslated baseline sites, `[[change]]` justifications) plus compact structural claim hashes/summaries so the committed file shrinks by an order of magnitude and never churns on Lean pretty-printer or binder-name changes.
3. **Close `panic-guard`'s coverage holes:**
   - Extend `LINTS` in `admin/panic-guard` to all panic lints (`unwrap_used`, `panic`, `expect_used`, `unreachable`, `todo`, `unimplemented`, `string_slice`, `indexing_slicing`, `arithmetic_side_effects`, `restriction`). About 190 sites in the published crates name one that it does not read, so this needs step 2's smaller manifest and a proof run. Audit or ratchet `assert!`/`assert_eq!` in production code, and remove the blanket exemption for new untranslated `rind/src/low/` `#[expect]` sites (`weaker`).
   - Add negative tests proving `#[expect(clippy::unwrap_used)]`, `#[expect(clippy::panic)]`, a new untranslated `rind/src/low/` `#[expect]`, and a vacuous premise all fail closed (`AGENTS.md`).
4. **Verify:**
   - Record before/after LOC (`proofs/panic-guard.toml` and `admin/panic-*`) and wall time in the PR body.
   - Run `admin/panic-guard-test`, `admin/panic-guard check`, `admin/panic-lints`, `just prove lean --changed`, and `just ci`.

## Hosts

- linux - runs `admin/kernel-replay.lean`, `admin/panic-guard`, and `just ci`

## Related

- [Consolidate and shrink the 118k-LOC admin/ verification tooling tree](/quest/m4/prune-admin-tooling.md) - shares the goal of retiring duplicate `admin/` Rust parsers
- [Total hostile-input panic-freedom is machine-checked in Lean](/quest/m2/tcb/panic-freedom/README.md) - parent panic-freedom epic
