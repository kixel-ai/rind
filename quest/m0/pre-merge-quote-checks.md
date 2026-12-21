# [S] Run hand-model Rust quote checks before merge

## Goal

Add a shared pre-merge hand-model quote-check script—building on `admin/check-quote.sh`, `admin/prove`, and `admin/check-quote-test`—invoked by both `admin/prove` and `sh/dispatch.sh`'s `ledger` task on relevant Rust, proof, and script changes, with tests for stale item separators and unrelated edits, so hand-model quote drift fails before merge rather than on `main` or weekly `prove`.

Non-goals: relaxing exact quote matching in `admin/proof-quotes` or `admin/check-quote.sh`, running Lean builds or Cargo dependency resolution during pre-merge `ledger`, or re-fixing `proofs/Rind/X86_64/Rsa/FunsExternal.lean` (the `#1454` missing blank line already landed on `main` in [kixel-ai/rind#2447](https://github.com/kixel-ai/rind/pull/2447)).

## Plan

Culprit PR: [kixel-ai/rind#1454](https://github.com/kixel-ai/rind/pull/1454) landed `proofs/Rind/X86_64/Rsa/FunsExternal.lean` with a `storage_crosses_page` quote missing the trailing blank line emitted by `admin/check-quote.sh:8-18` (`items`), which broke `admin/prove lean` on `main` because `check_quote` only ran inside full `admin/prove lean` (`admin/prove:3194-3656`) and never in pre-merge `just ci` / `ledger`.

Decided 2026-12-21 (maintainer, `/quest-import` for [#2450](https://github.com/kixel-ai/rind/issues/2450)): ✅ extract a shared hand-model quote-check script invoked by both `admin/prove` and `sh/dispatch.sh`'s `ledger` task on relevant `rind/src/`, `proofs/`, and quote-script changes, with regression tests for stale separators and unrelated edits (rejected: duplicating the quote list between `admin/prove` and `sh/dispatch.sh`; relaxing blank-line matching in `admin/proof-quotes`; running full `admin/prove lean` on PRs).

Implementation steps:

1. **Extract a shared repo-local hand-model quote-check script (e.g., `admin/check-hand-model-quotes`):**
   - Source `admin/check-quote.sh` (`admin/check-quote.sh:4-27`) and move the repo-local `check_quote` calls (`admin/prove:3195-3656`) and their coupled `only_quoted` guards (`admin/prove:3672-3695`) out of `admin/prove` into one shared script that writes extracted outputs into a caller-supplied or temporary directory without requiring Lean or Cargo.
   - Keep `check_quote Armv7/Curve25519/FunsExternal` (`admin/prove:3509-3525`, which resolves `subtle` and `curve25519-dalek` via `cargo metadata`) in `admin/prove` (or behind an opt-in flag that `admin/prove` passes) so pre-merge `ledger` stays fast and offline while `admin/prove` and `ledger` still share one source of truth for every repo-local `rind/src/` quote.
   - Have `admin/prove` call the shared script instead of duplicating the list, and include the new script in `admin/prove:7194`'s `result_hash` inputs alongside `admin/check-quote.sh`.
2. **Wire pre-merge dispatch in `sh/dispatch.sh` and `quest.toml`:**
   - Broaden `sh/dispatch.sh:121`'s `module ledger` regex (currently limited to `rind/src/low/(aarch64|generic/fiat|x86_64)/`) so edits to any quoted `rind/src/` file, `proofs/**/*.lean`, or the quote-check scripts trigger `ledger`, and run the shared script inside `check:ledger` (`sh/dispatch.sh:656-691`) when those paths (or `--all`) are selected.
   - Add the new script to `quest.toml:232-278` (`[tests.ledger].inputs`, whose `paths` already include `"rind/src/"` and `"proofs/"`) and `quest.toml:187-193` (`[tests.bench].inputs`), keeping unrelated edits outside `rind/src/`, `proofs/`, and quote scripts from triggering the quote check.
3. **Add regression tests (`admin/check-quote-test`, `sh/test-dispatch.sh`):**
   - Extend `admin/check-quote-test` with a stale-separator case (a quote matching every line except a missing trailing blank line after an item, reproducing the `#1454` `storage_crosses_page` failure) and verify `check_quote` rejects it.
   - Add a dispatch-selection check (in `sh/test-dispatch.sh`) confirming that edits to quoted `rind/src/` paths, `proofs/**/*.lean`, and the quote-check script trigger `ledger` / the quote check while an unrelated edit (e.g., a doc or test file outside those paths) does not.
4. **Verify:**
   - Run `just check` and `just ci` (`ledger`, `shell`, `bench`) to confirm the shared script runs in seconds and passes on the current tree with no Lean build.

## Closes

- [#2450](https://github.com/kixel-ai/rind/issues/2450)

## Related

- [Proof checks run fast on pushes and dev, with strict full verification on release gates](/quest/m0/proof-speed/README.md) - overarching proof-pipeline speed and reliability epic
