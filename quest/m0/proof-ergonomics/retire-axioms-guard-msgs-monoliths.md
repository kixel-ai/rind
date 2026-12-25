# [L] Retire Axioms.lean monoliths and 3,987 guard_msgs pins

## Goal

Retire the 19 monolithic `*Axioms*.lean` files (40,163 lines and 3,987 `#guard_msgs` blocks across `X86_64`, `Aarch64`, `Armv7`, `Portable`, `Mcu`, and `Argon2`) by recording reached HOL Light axioms in `benchmarks/lean-proofs*` from kernel replay, switching `admin/hol_replays.py` and `admin/ledger` off regex-scraping `Axioms.lean`, moving `#check_witness` into per-family `*Witnesses.lean` modules with a replacement completeness + `checkSpecBoundary` check, and then removing the `#print axioms` command-elaborator override in the same PR, so harmless refactors stop breaking brittle docstring snapshots and `--changed` stops re-elaborating 171-import sinks.

Non-goals: weakening kernel-replay axiom auditing (`proofs/allowed-axioms.jsonl`), weakening hypothesis-witness or `checkSpecBoundary` soundness (`Rind.HypothesisWitness`, `Rind.SpecBoundary`), changing `admin/external-kernels` (`nanoda`/`con-leche`, which already read kernel-replay export groups rather than `Axioms.lean`), or altering `ArmPilot.Axioms` / VG audit modules outside `proofs/Rind/`.

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` proof/CI velocity audit): ✅ record reached `hol_axioms` per theorem in `benchmarks/lean-proofs*` from kernel-replay dependency graphs and drop **all** `#guard_msgs in #print axioms` and `#guard_msgs in #check` pins across `proofs/Rind/**/*Axioms*.lean`, keeping `#check_witness` per family in `*Witnesses.lean` (rejected: keeping `#check` signature pins per family).

Evidence: `proofs/Rind/X86_64/Axioms.lean` (17,560 lines, 1,436 `#guard_msgs`, 171 imports) and `proofs/Rind/Aarch64/Axioms.lean` (9,636 lines, 869 `#guard_msgs`, 154 imports) are the #8 and #9 highest-churn files in the repository (82 and 78 commits in the last 600); 350 Codex sessions hit `Docstring on #guard_msgs does not match` 37 times, and git history shows recurring churn re-pinning snapshots after renames ([kixel-ai/rind#1673](https://github.com/kixel-ai/rind/pull/1673), [kixel-ai/rind#2371](https://github.com/kixel-ai/rind/pull/2371), [kixel-ai/rind#2466](https://github.com/kixel-ai/rind/pull/2466)).

Implementation guidance:
1. **Emit `hol_axioms` in kernel-replay verdicts (`admin/lean_dependencies.py`)**:
   - While summarizing each pinned theorem's kernel-replay dependency graph, record any reached generated HOL Light axiom names (`rind.<arch>.<name>` from `admin/hol-axioms*.toml`) in an optional `hol_axioms` field (omitted when empty) in `benchmarks/lean-proofs*`.
   - Keep `admin/kernel-replay.lean` + `proofs/allowed-axioms.jsonl` as the sole authoritative axiom allowlist check (verifying exact parity with the current `#print axioms` guards before deleting them).
2. **Switch `admin/hol_replays.py` and `admin/ledger` off `Axioms.lean` regex scraping**:
   - Update `admin/hol_replays.py:85-125` (`guards()`, `reached()`) to read each theorem's reached HOL Light axioms from `benchmarks/lean-proofs*` instead of regex-matching `/-- info: '...' depends on axioms: [...] -/` in `proofs/Rind/*/Axioms.lean`, and update `admin/hol-replays-test`.
   - Update `admin/ledger` comments/checks and `admin/lean-modules:354` (replacing `Rind.<family>.Axioms` seeds with per-family `*Witnesses.lean` / pinned theorem roots from `benchmarks/verified.toml`).
3. **Preserve missing-witness and `checkSpecBoundary` soundness before deleting `*Axioms*.lean`**:
   - Move every `#check_witness` command into its family's `*Witnesses.lean` module alongside the witness proof itself.
   - Add an explicit replacement for `HypothesisWitness.lean:43`'s `@[command_elab Lean.Parser.Command.printAxioms]` guard **in the same PR**:
     - Verify in `admin/lean-modules` / `admin/prove` (or a Lean check run over every pinned theorem in `benchmarks/verified.toml` and every theorem previously checked under `rind.requireWitness true`) that every non-exempt theorem has a checked `#check_witness` entry—so omitting a witness fails the build even without `#print axioms`.
     - For explicitly exempt unwitnessed theorems (such as the 49/62 unwitnessed ARMv7 P-521 theorems documented in `proofs/docs/ledger.md:121-123` while [kixel-ai/rind#2589](https://github.com/kixel-ai/rind/issues/2589) remains open), run an explicit `#check_spec_boundary <thm>` command in their family's `*Witnesses.lean` (or in kernel replay) so VG-spec leakage checks never drop.
   - Once both replacements are active and `*Axioms*.lean` are deleted, remove `@[command_elab Lean.Parser.Command.printAxioms]` and `rind.requireWitness` from `proofs/Rind/HypothesisWitness.lean` so `#print axioms` behaves normally everywhere.
   - Delete the 19 `*Axioms*.lean` / `*HashAxioms*.lean` monoliths (keep `proofs/Rind/BvAxioms.lean` only if any remaining caller needs `isBvAxiom`, or fold into `admin/kernel-replay.lean`), and update `quest.toml`, `sh/test_affected.py`, `admin/lean-modules-test`, `proofs/docs/`, and `CONTRIBUTING.md`.
4. **Verify**:
   - Because `admin/hol_replays.py`, `admin/lean_dependencies.py`, `admin/ledger`, and `benchmarks/lean-proofs*` are under `.github/CODEOWNERS`, coordinate maintainer approval per `CONTRIBUTING.md#signed-foundations`.
   - Add negative tests confirming that (a) dropping a `#check_witness` on a non-exempt pinned theorem fails, and (b) introducing a VG specification dependency on an exempt unwitnessed theorem fails `checkSpecBoundary`.
   - Confirm `admin/hol-replays-test`, `admin/test-lean-dependencies`, `admin/lean-modules-test`, `just prove lean --changed` (and a full `admin/prove lean` check on the final cutover), and `just ci` all pass with identical theorem verdicts and HOL Light replay coverage.

## Hosts

- linux - Lean proof checking and kernel replay run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Shard benchmarks/lean-proofs.json and decouple committed ledger and benchmark markdown](/quest/m0/proof-ergonomics/shard-lean-proofs-and-decouple-derived-docs.md) - complementary sharding of `benchmarks/lean-proofs*` (independent; can land in either order)
- [Replace hardcoded HypothesisWitness allowlists and add Rust-side Aeneas-compat lint](/quest/m0/proof-ergonomics/explicit-witness-command-and-aeneas-lint.md) - cleans up `#check_witness` diagnostics and allowlists without renaming the command or prematurely removing the `printAxioms` handler
- [Fix weekly nanoda build and refresh stale ECDSA lean-proofs.json verdicts](/quest/m0/fix-nanoda-and-stale-verdicts.md) - touches `Rind.Armv7.Rsa.Axioms` in `nanoda.yml`
