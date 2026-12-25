# [S] Replace hardcoded HypothesisWitness allowlists with declarative attributes

## Goal

Replace the hardcoded module and dispatch-model allowlists in `proofs/Rind/HypothesisWitness.lean` with declarative `@[rind_external]` / `@[rind_dispatch_model]` attributes and actionable `import all` error messages on `#check_witness` (keeping `#check_witness` and the `printAxioms` handler intact until `/quest/m0/proof-ergonomics/retire-axioms-guard-msgs-monoliths.md` lands its replacement).

Non-goals: renaming `#check_witness` or removing `@[command_elab Lean.Parser.Command.printAxioms]` before its missing-witness and `checkSpecBoundary` replacements land in `/quest/m0/proof-ergonomics/retire-axioms-guard-msgs-monoliths.md`.

## Plan

The Rust half, `admin/aeneas-lint`, is done.

Evidence:
- `proofs/Rind/HypothesisWitness.lean` hardcodes 5 `dispatchModels` (`L106-111`) and 5 `FunsExternal` module paths (`L148-152`). Under Lean 4.36's `module` system, omitting `import all` makes opaque externals degrade to `.axiomInfo`, triggering cryptic `...HaveAvx2.check is not opaque` errors (7 hits in 350 Codex sessions) with no fix hint.

Implementation guidance:
1. **Clean up `proofs/Rind/HypothesisWitness.lean` without weakening witness or boundary guards**:
   - Keep the existing `#check_witness` command name and keep `@[command_elab Lean.Parser.Command.printAxioms]` intact so `rind.requireWitness` and `checkSpecBoundary` continue enforcing every `*Axioms*.lean` pin until `/quest/m0/proof-ergonomics/retire-axioms-guard-msgs-monoliths.md` replaces them in one atomic cutover.
   - Replace the hardcoded `FunsExternal` / `Rsa.AssemblyExternal` / `dispatchModels` tables (`L106-111`, `L148-152`) with declarative `@[rind_external]` and `@[rind_dispatch_model]` attributes on the opaque declarations themselves (enforcing in `admin/lean-modules` / `admin/ledger` that those attributes appear only inside reviewed external modules, so no arbitrary proof file can mark a declaration external).
   - When `getConstInfo call` is `.axiomInfo` (not `.opaqueInfo`) on a non-axiom imported declaration, emit an actionable error naming the exact module: `import all <Module> so <call> retains its opaque definition`.
2. **Verify**:
   - Run `just check`, `just ci`, `just prove lean --changed`, and verify `Rind.HypothesisWitnessTest` / `Rind.BvWitnessTest` pass with the new actionable diagnostic tests.

## Hosts

- linux - Lean witness tests run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Retire Axioms.lean monoliths and 3,987 guard_msgs pins](/quest/m0/proof-ergonomics/retire-axioms-guard-msgs-monoliths.md) - moves `#check_witness` into per-family `*Witnesses.lean` and removes the `printAxioms` handler alongside its replacement completeness + `checkSpecBoundary` check
