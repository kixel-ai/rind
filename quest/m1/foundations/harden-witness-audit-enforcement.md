# [S] Close witness-spoofing and full-run owner gaps in olean-audit after #3087

## Goal

Close the two verification-enforcement gaps introduced when [#3087](https://github.com/kixel-ai/rind/pull/3087) replaced per-target `Rind/<Arch>/Axioms.lean` monoliths with 72 independent `proofs/Rind/<Arch>/Checks/*Witnesses.lean` files:

1. **Prevent witness spoofing for the 1,644 non-pinned contracts in `proofs/required-witnesses.txt`:**
   - Reject any required witness `thm` in `admin/olean-audit.lean:215-225` where the witness module itself declares `thm` (`cs.contains thm`), ensuring every `Checks/*Witnesses.lean` module witnesses an *imported* contract rather than a local fake `theorem rind.<arch>.<name> : True := trivial`.
   - Enforce unique declaration ownership across kernel-replay groups for every name in `proofs/required-witnesses.txt` (matching `admin/lean_dependencies.py:966-967`'s cross-group uniqueness check on the 632 benchmark pins), so colliding declarations in two separate modules of the same target cannot satisfy `required-witnesses.txt` in one replay group while a broken contract lives in another.
2. **Enforce full-run owner coverage in `admin/olean-audit.lean` and `admin/lean-modules`:**
   - Validate every owner inside `witness_inventory()` (`admin/lean-modules:817-821`) against a dotted Lean module-name pattern (e.g. `^[A-Z][A-Za-z0-9_]*(\.[A-Z][A-Za-z0-9_]*)*$`, not `admin/lean-modules:63`'s `MODULE` keyword regex) so non-module filenames under `proofs/Rind/*/Checks/*Witnesses.lean` cannot be credited as witness owners.
   - Pass `--all-witnesses` from `admin/prove_lib/lean.py:325-328` on full (non-`--changed`) runs so `admin/olean-audit.lean:260-274` fails if `required` names any owner module absent from `@replayed`.
3. **Verify with negative tests** (per `AGENTS.md`'s rule on verification-check changes) proving all three bad-evidence mutations are rejected.

Non-goals: reintroducing monolithic `Rind/<Arch>/Axioms.lean` files, modifying `HUMAN_REVIEWED_FOUNDATIONS` / `AWAITING_HUMAN_REVIEW`, or changing witness proof contents.

## Plan

Decided 2026-12-29 (maintainer, `/quest-plan` 24h PR audit): ✅ harden `#3087`'s distributed witness enforcement in `m1/foundations/` so the 1,644 non-pinned contracts in `proofs/required-witnesses.txt` have the same anti-spoofing and full-run coverage guarantees as the 632 pinned benchmark theorems.

Implementation steps:

1. **Reject locally declared witnessed contracts & unchecked full-run owners (`admin/olean-audit.lean`, `admin/prove_lib/lean.py`, `admin/lean-modules`):**
   - In `admin/olean-audit.lean:215-225` (`auditModule`), after populating `cs`, check `for thm in required do if cs.contains thm then errors := errors.push s!"{m}: required witness {thm} must be imported, not declared locally"`. (Verified at `08f63d665`: none of the 72 `Checks/*Witnesses.lean` modules declares any of the 2,276 witnessed contracts locally.)
   - Add an `--all-witnesses` flag to `admin/olean-audit.lean:260-274` that fails if any owner key in `required` is not in the `modules` set, and pass `--all-witnesses` from `admin/prove_lib/lean.py:325-328` whenever `not self.changed`.
   - Validate every owner inside `witness_inventory()` (`admin/lean-modules:817-821`) against a dotted Lean module-name regex (`^[A-Z][A-Za-z0-9_]*(\.[A-Z][A-Za-z0-9_]*)*$`) so any non-module filename matching the git glob fails loud.
2. **Enforce cross-group declaration uniqueness for `proofs/required-witnesses.txt` (`admin/kernel-replay.lean` / `admin/lean_dependencies.py`):**
   - Ensure kernel replay / `evidence_of()` checks that every contract listed in `proofs/required-witnesses.txt` has at most one declaration across all replay groups (or fails if any required-witness name causes a constant-name collision that splits replay groups in `admin/kernel-replay.lean:971-980`).
3. **Add negative fixtures & validate:**
   - Extend `admin/prove_lib/replay.py:olean_audit_fixtures()` (`admin/kernel-replay-fixtures/`) with negative cases verifying: (a) a witness module that declares `rind.test.contract` locally and runs `#check_witness` is rejected by `olean-audit.lean`; (b) `--all-witnesses` rejects a `--witnesses` file naming an owner absent from `@replayed`.
   - Extend `admin/test-lean-dependencies` and `admin/lean-modules-test` with negative tests verifying (a) duplicate declarations across replay groups for a `required-witnesses.txt` contract fail loud, and (b) a non-module `*Witnesses.lean` path is rejected by `witness_inventory()`.
   - Run `just prove lean --changed`, `admin/test-lean-dependencies`, `admin/lean-modules-test`, `admin/prove-lib-test`, and `just ci`.

## Hosts

- linux - builds and replays `.olean` fixtures and runs `admin/olean-audit.lean` on Linux

## Related

- [End-to-end ✓ red-team mutation suite](/quest/m1/foundations/checkmark-red-team-mutation-suite.md) - complementary mutation testing of the `✓` audit pipeline
