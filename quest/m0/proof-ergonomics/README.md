# Eliminate proof merge conflicts, monolith churn, and Lean authoring traps

## Goal

Remove the recurring structural drag across `proofs/` and `admin/prove`: sharding committed proof verdicts, `benchmarks/verified.toml`, and foundation registries while decoupling derived docs and inlining hand-model quotes so disjoint proof PRs stop colliding in the merge queue; making `just prove lean --changed` delta-scoped with per-triple Charon target dirs and manifest-driven family narrowing; decoupling upstream Lean DAG hubs (`RindIsa.Proven` -> `AssemblyAxiom` -> `Abi`, `TypesExternal`/`Simd`/`Der`, `Spec`, `FunsExternal`, `Core`) and enforcing leaf-proof visibility hygiene; retiring the 40k-line `*Axioms*.lean` `#guard_msgs` monoliths (alongside replacing the `#print axioms` elaborator override with explicit witness-completeness and `checkSpecBoundary` checks) and monolithic `AssemblyBoundary.lean`; isolating generated Lean files out of tracked directories and replacing the 179-call `sed` comment-directive preprocessor; decomposing `admin/prove`'s Bash monolith; factoring duplicated assembly Hoare/CT boilerplate into one shared library with a `maxHeartbeats` budget; and replacing hardcoded `HypothesisWitness` allowlists + late Aeneas failures with declarative attributes, actionable `import all` errors, and fast Rust-side lints.

Non-goals: weakening Lean kernel replay, `CODEOWNERS` foundation review, constant-time guarantees, or duplicating `quest/m0/proof-speed/*` wall-time optimizations or `quest/m1/foundations/*` TCB minimization quests.

## Plan

All quests in this group are structured to run independently in parallel (linked by `## Related` rather than hard `## Required` chains unless strictly unavoidable). Quests that modify `CODEOWNERS`-protected files (`benchmarks/lean-proofs*`, `admin/hol_replays.py`, `admin/lean_dependencies.py`, `admin/ledger`, `admin/bench-report`) follow `CONTRIBUTING.md#signed-foundations` for maintainer approval.

## Related

- [Proof checks run fast on pushes and dev, with strict full verification on release gates](/quest/m0/proof-speed/README.md) - complementary Lean replay and cache wall-time optimizations
- [Minimize and quarantine Rind's proof foundations](/quest/m1/foundations/README.md) - proof-trust foundations work directly accelerated by these ergonomic fixes
