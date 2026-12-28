# [M] Close --changed verdict-skipping holes, reconcile Sail TCB prose, and delete CODEOWNERS

## Goal

Restore soundness of scoped Lean verdict checking (`#2961`), reconcile `#3007`'s `ArmPilot` demotion across `admin/lean_foundations.py` and `benchmarks/verified.toml`, and delete `.github/CODEOWNERS` in favor of stricter `AGENTS.md` guidance on `admin/` edits:

- `admin/lean-modules --changed` triggers `verdicts-full` whenever `admin/kernel-replay.lean` changes, verifies that every modified entry in `benchmarks/lean-proofs.json` belongs to a replayed theorem (escalating to `verdicts-full` only when an un-replayed entry changed, so ordinary single-module refreshes keep `#2961`'s scoping), detects prover conclusion changes in `--delta` mode, and fixes dead/missing `OWNERS` entries (`Kdf`, `XWing`, `Symmetric`, `ChaChaApi`).
- `admin/lean_foundations.py:AUDITED_FOUNDATIONS`, `proofs/docs/trust-base.md`, `proofs/Rind/Aarch64/Machine.lean`, and `benchmarks/verified.toml` no longer contradict `#3007` by leaving `Arm ASL via Sail` unqualified or describing unaudited `ArmPilot` proofs as `"on Arm's Sail model"`.
- `.github/CODEOWNERS` is deleted (eliminating routine bot-PR / decision-spam ceremony on `admin/`, `benchmarks/`, and `proofs/`), while preserving the bot-opened PR + `@kixelated` GitHub approval signature mechanism strictly for `HUMAN_REVIEWED_FOUNDATIONS` and `AWAITING_HUMAN_REVIEW` edits, and tightening `AGENTS.md` to ask agents to pause and reconsider before changing `admin/` proof-checking or mark-gating tools.

Non-goals: signing `HUMAN_REVIEWED_FOUNDATIONS` (owned by [maintainer-review-current-checkmarks](/quest/m1/foundations/maintainer-review-current-checkmarks.md)), decomposing `admin/prove` (owned by [decompose-admin-prove](/quest/m0/proof-ergonomics/decompose-admin-prove.md)), or proving `ArmPilot` equal to Sail's output (tracked in [#2689](https://github.com/kixel-ai/rind/issues/2689)).

## Plan

Decided 2026-12-27 (maintainer, `/quest-plan` PR audit review): ✅ delete `.github/CODEOWNERS` to cut decision spam and instead make `AGENTS.md` stricter about `admin/` changes, asking agents to pause and reconsider before editing proof/verification tooling while keeping the hard rule that agents never add, edit, or re-hash `HUMAN_REVIEWED_FOUNDATIONS` or extend `AWAITING_HUMAN_REVIEW` (rejected: expanding `.github/CODEOWNERS` to 12–13 additional `admin/` paths including `admin/prove`; protecting only small policy files under `.github/CODEOWNERS`).

1. **Fix `#2961`'s `--changed` and `--delta` soundness holes (`admin/lean-modules`, `admin/lean_dependencies.py`):**
   - Restore `admin/kernel-replay.lean` to `CHECKS["verdicts"]` / `VERDICTS_FULL` (`admin/lean-modules:346-358`) so changes to the replay/statement/foundation-hash extractor always run `verdicts-full`.
   - Keep `benchmarks/lean-proofs.json` *outside* `VERDICTS_FULL` (preserving `#2961`'s single-module scoping and `admin/lean-modules-test:829-833`), and instead inspect which theorem entries in `benchmarks/lean-proofs.json` changed relative to `merge_base`: if any modified or deleted snapshot entry does not belong to a theorem already selected for replay (or if top-level metadata other than the expected checksum changed out of band), escalate to `verdicts-full`.
   - Close the `--delta` prover-conclusion blind spot (`admin/lean_dependencies.py:1705-1713` and `admin/lean-modules:473-549`): either persist a hash of each prover's `(concludes, establishes)` in `benchmarks/lean-proofs.json` (triggering exit `3` on mismatch), or always escalate to `verdicts-full` whenever a replayed module owns any theorem cited in another unreplayed theorem's `by` list. Do not rely on `statements_changed()`'s regex (which misses `open`, `variable`, `notation`, `macro`, `local`/`scoped`, structure fields, and Rust-only diffs).
   - Fix `admin/lean-modules:42,51-52,732` so `candidates` uses `families | KDFS` (making `"Kdf"` live rather than dead code), and add `"XWing"`, `"Symmetric"`, and `"ChaChaApi"` to `OWNERS` so scoping does not rely accidentally on `TypesExternal` reverse imports.
   - Add negative regression tests in `admin/lean-modules-test` / `admin/lean-verdicts-test` / `admin/test-lean-dependencies` verifying that: (a) editing `admin/kernel-replay.lean` selects `verdicts-full`; (b) a normal delta refresh of a replayed theorem in `benchmarks/lean-proofs.json` stays scoped while an edit to an unreplayed theorem entry escalates to `verdicts-full`; and (c) changing a prover's conclusion or modifier (`open`, `variable`, `local def`) forces verdict verification.
2. **Reconcile `#3007`'s `ArmPilot` demotion across TCB files and `benchmarks/verified.toml`:**
   - Update `Foundation("Arm ASL via Sail", ...)` in `admin/lean_foundations.py:98-99` with an explicit `note` (stating that no `✓` may rely on it until the three conditions in `proofs/docs/aarch64-sail.md` hold, matching `proofs/docs/trust-base.md:283-286`) so `admin/ledger fix` never renders an unqualified blank `Scope` cell at `proofs/docs/trust-base.md:298`.
   - Update `proofs/Rind/Aarch64/Machine.lean:9` (from `#2681`) and every stale `"on Arm's Sail model"` description in `benchmarks/verified.toml` (including `#3014`'s entries at lines `3607`, `3622`, `3637` and pre-existing rows like `3649`) to refer accurately to Rind's unaudited `ArmPilot` slice of Arm's Sail model, and add a lint check in `admin/ledger` or `admin/bench-report` rejecting unqualified `"Arm's Sail model"` claims until the three conditions pass.
   - Document `SysV.CallDesc.limit = some (2 ^ 63)`'s user-space virtual address assumption (`proofs/Rind/X86_64/Generated/MontLinked.lean:73-128`) in `proofs/docs/trust-base.md`, and clean up raw-substring rewriting in `shared()` (`admin/lean_dependencies.py:181-191`) to rewrite structured JSON tokens rather than raw substrings.
3. **Delete `.github/CODEOWNERS` and tighten `AGENTS.md` on `admin/` changes:**
   - Delete `.github/CODEOWNERS` and clean up stale `.github/CODEOWNERS` and ruleset references across `AGENTS.md`, `CONTRIBUTING.md`, `admin/lean_foundations.py`, `admin/translation-cache.sh`, `admin/ledger` / self-tests, and open quests that still reference CODEOWNERS rulesets (including `quest/m1/foundations/maintainer-review-current-checkmarks.md`, `quest/m1/foundations/sail-ci-drift-and-signable-cpu-state.md`, and `quest/m0/proof-ergonomics/shard-lean-proofs-and-decouple-derived-docs.md`).
   - **Preserve the foundation-signature mechanism:** a PR that adds, edits, or re-hashes a `HUMAN_REVIEWED_FOUNDATIONS` entry, or extends `AWAITING_HUMAN_REVIEW`, is still opened by the bot account and merged only with `@kixelated`'s recorded GitHub approval (that GitHub approval remains the maintainer's signature). Drop `.github/CODEOWNERS`, ruleset CODEOWNERS enforcement, and the bot-PR requirement only for all other files `.github/CODEOWNERS` previously listed.
   - Strengthen `AGENTS.md` with an explicit rule telling agents to pause, reconsider, and verify carefully before editing `admin/` verification, proof-checking, or mark-gating scripts (preferring deletion or fixing the underlying code over loosening a check or adding meta-machinery), alongside the preserved bot-PR + `@kixelated` GitHub approval rule for `HUMAN_REVIEWED_FOUNDATIONS` and `AWAITING_HUMAN_REVIEW`.
4. **Validation:**
   - Run `just ci`, `admin/ledger check`, `admin/ledger-test`, `admin/test-lean-dependencies`, `admin/lean-modules-test`, `admin/lean-verdicts-test`, `quest check`, and `just prove lean --changed`.

## Hosts

- linux - Lean proof and verdict-scoping test suites run on Linux

## Related

- [Maintainer reviews and hash-pins the foundations of today's live ✓ entries](/quest/m1/foundations/maintainer-review-current-checkmarks.md) - signs `HUMAN_REVIEWED_FOUNDATIONS` for the 5 live `✓` entries
- [Decompose the 7,437-line admin/prove Bash monolith into modular Python](/quest/m0/proof-ergonomics/decompose-admin-prove.md) - separates `admin/prove` orchestration from mark-gating logic
- [Shard benchmarks/lean-proofs.json and decouple committed ledger and benchmark markdown](/quest/m0/proof-ergonomics/shard-lean-proofs-and-decouple-derived-docs.md) - preserve out-of-band snapshot escalation across sharded `benchmarks/lean-proofs/`
