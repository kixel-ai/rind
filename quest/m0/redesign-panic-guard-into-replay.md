# [S] Redesign panic-guard into kernel-replay and retire the 16k-line TOML snapshot

## Goal

Shrink [PR #3169](https://github.com/kixel-ai/rind/pull/3169)'s `+18,124`-LOC `panic-guard` footprint and close its confirmed blind spots without weakening hostile-input panic-freedom enforcement:

1. **Retire the monolithic 16,012-line / 854 KB `proofs/panic-guard.toml` raw-`ppExpr` snapshot:** Replace it with a small waiver/exception manifest (holding only `open` sites, untranslated sites, and `[[change]]` reasons) plus compact normalized structural keys/hashes (or sharded per-target files without 313 KB of verbatim `ppExpr` strings) so routine PRs and Lean upgrades stop colliding on one 16k-line file.
2. **Fold `PanicFree`/`WP.spec` claim extraction into `admin/kernel-replay.lean`:** Eliminate the standalone 258-line `admin/panic-guard.lean` second full-`.olean` reload pass (`loadExts := true` + `ppExpr`), extracting the needed claim facts during `kernel-replay` (which already loads every module once).
3. **Rebuild `admin/panic-lints` on `admin/panic-guard`'s shared Rust tokenizer across all panic lints:** Move `admin/panic-guard`'s existing Rust tokenizer (`tokens`/`closing`/`arguments`/`expects` at `admin/panic-guard:67-237`, which already nests block comments, strips `r#`, matches brackets, recurses into `cfg_attr`, and rejects `impl`/`trait` attributes) into one shared Python module (keeping `structure-source` and `panic-guard` build-free rather than compiling a `syn` crate), rebuild `admin/panic-lints` on it (closing the five confirmed `admin/panic-lints` regex bypasses: `#[allow]` on `impl`/`trait`/`macro_rules!`, nested `[]` inside an attribute before `mod`, `#[cfg_attr(false, path = "fiat/...")]` spoofing, `r#clippy::panic` raw identifier paths, and nested block comments before crate attributes), cover **every** panic lint (`clippy::indexing_slicing`, `clippy::arithmetic_side_effects`, `clippy::unwrap_used`, `clippy::panic`, `clippy::expect_used`, `clippy::unreachable`, `clippy::todo`, `clippy::unimplemented`, `clippy::string_slice`, `clippy::restriction`), close the bypass where `#[expect(clippy::unwrap_used)]` or `#[expect(clippy::panic)]` passes `panic-guard` today (`admin/panic-guard:63`), and audit or explicitly ratchet `assert!`/`assert_eq!` in production code.
4. **Close the `rind/src/low/` blanket exemption and strengthen vacuous-premise checks:** Stop unconditionally exempting new `#[expect]` sites in untranslated `rind/src/low/**` files (`admin/panic-guard:811, 815, 825`) so new sites require explicit waiver/ratchet tracking, and strengthen `False`/vacuous-premise rejection beyond literal `isConstOf ``False` (`admin/panic-guard.lean:56-73, 103`).

Non-goals: loosening any existing `PanicFree` theorem or ratchet invariant, duplicating the 12 chosen-salt RSA PSS `WP.spec` restatement in [fix-panic-guard-do-block-claims](/quest/m0/fix-panic-guard-do-block-claims.md), or weakening `admin/panic-lints` module-level `#![allow]` checks in fix-false-green-zeroing-panic-and-ct-gates.

## Plan

Decided 2027-01-01 (Maintainer, `/quest-plan` 35h PR audit): ✅ redesign [PR #3169](https://github.com/kixel-ai/rind/pull/3169) in place—shrinking `proofs/panic-guard.toml` to exceptions/waivers + compact structural keys without raw `ppExpr`, folding claim extraction into `admin/kernel-replay.lean`, and unifying `admin/panic-lints` + `admin/panic-guard` across all panic lints—rather than reverting `#3169` outright or keeping its 16k-line `ppExpr` snapshot architecture (rejected: keeping `#3169`'s monolithic TOML and patching only its immediate gaps; reverting `#3169` now and re-implementing from scratch).

Amended 2027-01-02 (Orchestrator, `/quest-plan` 23-PR audit): ✅ move `admin/panic-guard:67-237`'s existing Rust tokenizer (`tokens`/`closing`/`arguments`/`expects`) into one shared Python module and rebuild `admin/panic-lints` on it (keeping `structure-source` build-free) to close the five verified `admin/panic-lints` regex bypasses (`impl`/`trait`/`macro_rules!` `#[allow]`, nested `[]` before `mod`, `cfg_attr(false, path = "fiat/...")`, `r#clippy::panic`, and nested block comments) and cover or explicitly ratchet `assert!`/`assert_eq!` (rejected: continuing to patch `admin/panic-lints` regexes piecemeal; introducing a compiled `proc-macro2`/`syn` binary into `structure-source`).

Implementation steps:

1. **Fold claim extraction into `admin/kernel-replay.lean`:**
   - Emit compact structural `PanicFree` / `WP.spec` / `WP.dspec` claim records (function name, target, normalized fixed-arg/premise fingerprint—no raw `ppExpr` strings, no `loadExts := true` extra pass) from `admin/kernel-replay.lean` (or a shared replay helper running in the same `.olean` load) and delete `admin/panic-guard.lean` + `admin/panic-guard-fixture.lean` (moving its negative fixtures into `kernel-replay`'s fixture suite).
   - Strengthen vacuous/divergent premise rejection beyond literal `isConstOf ``False`.
2. **Shrink `proofs/panic-guard.toml`:**
   - Keep only the small tracked waiver/exception set (`open` sites, untranslated baseline sites, `[[change]]` justifications) plus compact structural claim hashes/summaries so the committed file shrinks by an order of magnitude and never churns on Lean pretty-printer or binder-name changes.
3. **Share `panic-guard`'s Rust tokenizer with `panic-lints` and close coverage holes:**
   - Extract `admin/panic-guard:67-237`'s `tokens`/`closing`/`arguments`/`expects` into a shared Python module and rebuild `admin/panic-lints` on top of it (coordinating with [PR #3281](https://github.com/kixel-ai/rind/pull/3281), [PR #3286](https://github.com/kixel-ai/rind/pull/3286), and `#3329`), keeping `structure-source` build-free.
   - Extend `admin/panic-guard:63` to all panic lints (`unwrap_used`, `panic`, `expect_used`, `unreachable`, `todo`, `unimplemented`, `string_slice`, `indexing_slicing`, `arithmetic_side_effects`, `restriction`), audit/ratchet `assert!`/`assert_eq!` in production code, and remove the blanket exemption for new untranslated `rind/src/low/` `#[expect]` sites (`admin/panic-guard:811, 815, 825`).
   - Add negative tests proving `#[expect(clippy::unwrap_used)]`, `#[expect(clippy::panic)]`, a new untranslated `rind/src/low/` `#[expect]`, a vacuous premise, `#[allow(clippy::panic)] impl Foo {}`, `#[allow(clippy::panic)] #[foo([1, 2])] mod a;`, `#[cfg_attr(false, path = "fiat/a.rs")]`, `#![allow(r#clippy::panic)]`, and nested block comments before crate attributes all fail closed (`AGENTS.md`).
4. **Verify:**
   - Record before/after LOC (`proofs/panic-guard.toml` and `admin/panic-*`) and wall time in the PR body.
   - Run `admin/panic-guard-test`, `admin/panic-guard check`, `admin/panic-lints`, `just prove lean --changed`, and `just ci`.

## Hosts

- linux - runs `admin/kernel-replay.lean`, `admin/panic-guard`, and `just ci`

## Related

- [Restate chosen-salt RSA PSS PanicFree claims via WP.spec and remove panic-guard do-block special cases](/quest/m0/fix-panic-guard-do-block-claims.md) - sibling `panic-guard` fix removing `Aeneas.Std.bind` special cases
- [Consolidate and shrink the 118k-LOC admin/ verification tooling tree](/quest/m4/prune-admin-tooling.md) - shares the goal of retiring duplicate `admin/` Rust parsers
- [Total hostile-input panic-freedom is machine-checked in Lean](/quest/m2/tcb/panic-freedom/README.md) - parent panic-freedom epic
