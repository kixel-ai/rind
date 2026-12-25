# [M] Replace hardcoded HypothesisWitness allowlists and add Rust-side Aeneas-compat lint

## Goal

Replace the hardcoded module and dispatch-model allowlists in `proofs/Rind/HypothesisWitness.lean` with declarative `@[rind_external]` / `@[rind_dispatch_model]` attributes and actionable `import all` error messages on `#check_witness` (keeping `#check_witness` and the `printAxioms` handler intact until `/quest/m0/proof-ergonomics/retire-axioms-guard-msgs-monoliths.md` lands its replacement), and add a <1s `just check` lint over Aeneas-translated Rust modules catching documented Aeneas-fatal Rust idioms (`get_mut(start..)` silent wrong write-back, `split_at_mut_checked`, `.map(Self)`, `into_public(<cmp>)`, `trait Array`, `UnwindSafe`), so agents get immediate 1-second feedback instead of cryptic Lean errors after waiting for a Lean slot.

Non-goals: patching upstream Aeneas or Charon, renaming `#check_witness`, removing `@[command_elab Lean.Parser.Command.printAxioms]` before its missing-witness and `checkSpecBoundary` replacements land in `/quest/m0/proof-ergonomics/retire-axioms-guard-msgs-monoliths.md`, or flagging untranslated assembly/SIMD wrappers without an escape hatch.

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` proof/CI velocity audit): ✅ scan **all** Aeneas-translated Rust modules (derived from the extraction manifest, plus `rind/src/mid/` and `rind/src/high/`) with an explicit `// aeneas-lint: allow(<rule>, reason = "...")` escape hatch for intentionally opaque items (rejected: scanning only `rind/src/mid/` and `rind/src/high/`).

Evidence:
- `proofs/Rind/HypothesisWitness.lean` hardcodes 5 `dispatchModels` (`L106-111`) and 5 `FunsExternal` module paths (`L148-152`). Under Lean 4.36's `module` system, omitting `import all` makes opaque externals degrade to `.axiomInfo`, triggering cryptic `...HaveAvx2.check is not opaque` errors (7 hits in 350 Codex sessions) with no fix hint.
- `UPSTREAM.md:360-500` documents 13 Rust idioms that break Aeneas or silently generate wrong Lean semantics (notably `get_mut(start..)` writing back `s' ++ s.drop start` instead of `s[..start] ++ s'`, Aeneas `#1534`), none of which are checked before Charon+Aeneas runs.

Implementation guidance:
1. **Clean up `proofs/Rind/HypothesisWitness.lean` without weakening witness or boundary guards**:
   - Keep the existing `#check_witness` command name and keep `@[command_elab Lean.Parser.Command.printAxioms]` intact so `rind.requireWitness` and `checkSpecBoundary` continue enforcing every `*Axioms*.lean` pin until `/quest/m0/proof-ergonomics/retire-axioms-guard-msgs-monoliths.md` replaces them in one atomic cutover.
   - Replace the hardcoded `FunsExternal` / `Rsa.AssemblyExternal` / `dispatchModels` tables (`L106-111`, `L148-152`) with declarative `@[rind_external]` and `@[rind_dispatch_model]` attributes on the opaque declarations themselves (enforcing in `admin/lean-modules` / `admin/ledger` that those attributes appear only inside reviewed external modules, so no arbitrary proof file can mark a declaration external).
   - When `getConstInfo call` is `.axiomInfo` (not `.opaqueInfo`) on a non-axiom imported declaration, emit an actionable error naming the exact module: `import all <Module> so <call> retains its opaque definition`.
2. **Fast (<1s) Rust-side Aeneas-compat lint in `admin/structure` (`[tests.structure-source]` / `just check`)**:
   - Derive the scanned Rust files from the Aeneas extraction targets (reading `admin/prove` / `proofs/extract/*.toml` `--start-from`/`--include` module roots plus `rind/src/mid/` and `rind/src/high/`, skipping `#[cfg(test)]` blocks and lines annotated with `// aeneas-lint: allow(<rule>, reason = "...")`).
   - Flag the high-confidence `UPSTREAM.md` pitfalls:
     - `.get_mut(<expr>..)` (`RangeFrom` mutable slice write-back bug, Aeneas `#1534`) — suggest `.get_mut(start..end)`
     - `.split_at_mut_checked(` (Aeneas `#1641`) — suggest `get_mut` + `checked_sub`
     - `.map(Self)` / `.map(Self::...)` / `.and_then(<[u8]>::first_chunk)` inside generic impls (Aeneas `#1636`, `#1193`) — suggest direct constructor application
     - `into_public(` passed a direct comparison expression (`<`, `<=`, `>`, `>=`, `==`, `!=`) (Aeneas `#920`) — suggest a `-> bool` helper
     - `trait Array` in translated modules (Aeneas `#1554`) and `UnwindSafe` / `RefUnwindSafe` supertraits on translated traits (Aeneas `#1642`).
   - Add unit tests in `admin/structure` (or `admin/structure-test`) covering each rule and the `aeneas-lint: allow(...)` escape hatch.
3. **Verify**:
   - Run `just check`, `just ci`, `just prove lean --changed`, and verify `Rind.HypothesisWitnessTest` / `Rind.BvWitnessTest` pass with the new actionable diagnostic tests.

## Hosts

- linux - Lean witness tests run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Retire Axioms.lean monoliths and 3,987 guard_msgs pins](/quest/m0/proof-ergonomics/retire-axioms-guard-msgs-monoliths.md) - moves `#check_witness` into per-family `*Witnesses.lean` and removes the `printAxioms` handler alongside its replacement completeness + `checkSpecBoundary` check
- [Decompose the 7,437-line admin/prove Bash monolith into modular Python](/quest/m0/proof-ergonomics/decompose-admin-prove.md) - provides declarative `proofs/extract/*.toml` for the scanned-module list
