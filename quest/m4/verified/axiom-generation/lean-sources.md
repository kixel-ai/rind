# [M] Axioms restating Lean theorems are generated from them

## Goal

Each axiom that restates a Lean theorem, other than VG's, is generated from that theorem's statement, with the hand-written statement proven from it under the same name. That covers BAIF's curve25519-dalek theorems in `Armv7/Dalek` (12), and rind's own Lean proofs of its assembly: `Aarch64/Sha256Hw` and `X86_64/RsaMont`'s `bn_mul4x_mont`, `bn_mulx4x_mont`, `bn_sqrx8x_mont`, and `bn_sqr8x_mont`. `admin/prove` fails when a generated axiom differs from what its theorem states at the pinned revision.

## Plan

- **Dalek.** `admin/import-dalek` vendors BAIF's specs but not its theorems, which build against BAIF's own Aeneas release. Vendor each cited theorem's statement text, not its proof, at the pinned revision, byte for byte. Elaborate that text against rind's translation, which `admin/prove dalek` already checks has the same definitions, and emit it as the axiom. Only the namespace mapping from BAIF's translation to rind's is trusted, and it is a fixed table. Any other difference fails the run.
- **rind's own Lean assembly proofs.** The theorem about the program lives in the same Lean environment. A Lean metaprogram reads its type and emits the axiom about the wrapper through the same kind of vocabulary as [the HOL Light generator](/quest/m4/verified/axiom-generation/generator.md): the program's memory reads become the wrapper's arguments, and its result becomes the wrapper's result. The trusted bridge narrows to "this wrapper runs that program", which `admin/prove lean`'s byte check already backs.
- Generated axioms go in `Rind/<Arch>/Generated/` beside the HOL Light ones, and are checked the same way.
- This quest needs nothing from the HOL Light generator, so it can land first. If it does, it owns the `Generated/` layout and the generator would follow it.
