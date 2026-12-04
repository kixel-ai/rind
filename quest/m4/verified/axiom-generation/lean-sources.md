# [M] Axioms restating Lean theorems are generated from them

## Goal

Each axiom that restates a Lean theorem, other than VG's, is generated from that theorem's statement, and the hand-written statement is proven from it under the same name. `admin/prove` fails when a generated axiom differs from what its theorem states at the pinned revision. That covers:

- BAIF's curve25519-dalek theorems in `Armv7/Dalek` (12);
- rind's own Lean proofs of its assembly: `Aarch64/Sha256Hw`, and `X86_64/RsaMont`'s `bn_mul4x_mont`, `bn_mulx4x_mont`, `bn_sqrx8x_mont`, and `bn_sqr8x_mont`.

## Plan

- **Dalek.**
  - `admin/import-dalek` vendors BAIF's specs but not its theorems, which build against BAIF's own Aeneas release, as does the translation `admin/prove dalek` compares.
  - Elaborate each cited theorem in BAIF's environment, at the pinned revision, in the job `admin/prove dalek` already runs, and print its statement.
  - Map that statement into rind's translation with an explicit, fixed table. The table covers module names, and BAIF's point representation and predicates to the opaque ones rind states them with: `toPoint` to `EdwardsPoint.toPoint`, and `OnCurve` with `IsBounded` to `EdwardsPoint.Valid`.
  - The table is trusted. Any construct it does not map fails the run.
- **rind's own Lean assembly proofs.**
  - The theorem about the program lives in the same Lean environment. A Lean metaprogram reads its type and emits the axiom about the wrapper, under [the HOL Light generator's](/quest/m4/verified/axiom-generation/generator.md) rules: the program's memory reads become the wrapper's arguments, its result becomes the wrapper's result, and the frame is checked before it drops.
  - The trusted bridge narrows to "this wrapper runs that program", which `admin/prove lean`'s byte check already backs.
- Generated axioms go in `Rind/<Arch>/Generated/` beside the HOL Light ones, are checked the same way, and move their `Axioms.lean` pins and `admin/ledger` groups with them.
- This quest needs nothing from the HOL Light generator, so it can land first. If it does, it owns the `Generated/` layout and the generator follows it.
