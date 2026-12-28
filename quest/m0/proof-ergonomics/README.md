# Eliminate proof merge conflicts, monolith churn, and Lean authoring traps

## Goal

Remove the recurring structural drag across `proofs/` and `admin/prove`: sharding committed proof verdicts and `benchmarks/verified.toml` while decoupling derived docs and inlining hand-model quotes so disjoint proof PRs stop colliding in the merge queue; making `just prove lean --changed` delta-scoped with per-triple Charon target dirs and manifest-driven family narrowing; decoupling upstream Lean DAG hubs (`TypesExternal`/`Simd`/`Der`, `Spec`, `FunsExternal`, `Core`); retiring the 40k-line `*Axioms*.lean` `#guard_msgs` monoliths (alongside replacing the `#print axioms` elaborator override with explicit witness-completeness and `checkSpecBoundary` checks); isolating generated Lean files out of tracked directories and replacing the 179-call `sed` comment-directive preprocessor; decomposing `admin/prove`'s Bash monolith; and replacing hardcoded `HypothesisWitness` allowlists + late Aeneas failures with declarative attributes, actionable `import all` errors, and fast Rust-side lints.

Non-goals: weakening Lean kernel replay, maintainer review of signed foundations, constant-time guarantees, or duplicating `quest/m0/proof-speed/*` wall-time optimizations or `quest/m1/foundations/*` TCB minimization quests.

## Plan

Quests in this group can run independently in parallel. Use `## Related` links unless a dependency requires `## Required`. Follow `AGENTS.md` when changing verification tools.

## Related

- [Proof checks run fast on pushes and dev, with strict full verification on release gates](/quest/m0/proof-speed/README.md) - complementary Lean replay and cache wall-time optimizations
- [Minimize and quarantine Rind's proof foundations](/quest/m1/foundations/README.md) - proof-trust foundations work directly accelerated by these ergonomic fixes
