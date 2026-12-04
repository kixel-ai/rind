# Imported theorems' axioms are generated, not hand-restated

## Goal

`admin/prove` fails when an axiom in `proofs/Rind/<Arch>/` that restates a theorem from another proof, other than VG's, says more than that theorem at its pinned revision. Each such axiom is generated from the theorem's own statement, and the statement a proof uses is a Lean theorem derived from the generated axiom. Only the generator, its vocabulary table, and its list of dropped machine preconditions are trusted in place of about 200 hand restatements. Vale's and NSym's 6 axioms are quoted and pinned instead. Out of scope: re-proving upstream theorems in Lean ([the m4 rules](/quest/m4/verified/README.md#rules) settle that), VG's axioms ([binding-soundness](/quest/m2/verified-garbage/binding-soundness.md) owns them), and porting rind's HOL Light proofs to Lean ([m5](/quest/m5/verified/hol-light-to-lean.md)).

## Plan

Why (maintainer, 2026-12-04, /quest-plan): today each axiom is hand-written Lean whose docstring links its theorem, and only review keeps a restatement from saying more than the theorem. `admin/vg-binding` checks VG's citations, but nothing checks the others: s2n-bignum's 141, mlkem-native's and s2n-bignum's ML-KEM and ML-DSA routines' 17, rind's own HOL Light proofs' ~27, BAIF's dalek's 12, rind's Lean assembly proofs' ~6, Vale's 5, and NSym's 1. One over-strong restatement makes every theorem resting on it unsound, and no tool would catch it.

- Depth: ✅ generate each axiom from the theorem's statement and prove the hand-written statement from it (rejected: quote each theorem's statement and check the quote against the pinned source, which still leaves the Lean side to review; check only that the citation names the routine's theorem, as `admin/vg-binding` does, which misses an over-strong statement). Why: the reshaping a restatement does, such as `bignum_montmul_p256_spec` moving s2n-bignum's precondition `x * y ≤ 2^256 * p_256` into its result as an implication, becomes a Lean proof, and what is trusted becomes one generator rather than each of ~200 statements.
- Sources: ✅ generate from HOL Light and Lean, and quote and pin Vale's and NSym's (rejected: HOL Light only, which leaves the Lean-to-Lean seams to review even though Lean reads those statements directly; every source, which writes an F* and an NSym parser for 6 axioms).
- Milestone: m4, beside the other work on [the epic](/quest/m4/verified/README.md)'s goal of the smallest trust base.
- The composition rule still holds: one axiom per routine, about its opaque Rust wrapper. What changes is who writes the axiom.

The epic's own work, once every child lands:

- Amend [the composition rule](/quest/m4/verified/README.md#composition-rule): the axiom is generated, the hand-written statement is a theorem proven from it, and its trust line names the generator, the vocabulary table, and the dropped-precondition list rather than each restatement.
- Make `admin/ledger` fail on an `axiom` outside the generated files, VG's `Vg*.lean`, and the quoted Vale and NSym files, so a new hand restatement cannot land.
- Update [`proofs/README.md`](/proofs/README.md#tcb--axiom-ledger)'s ledger and trust base, and `admin/ledger`'s "Checked" column, to say what each group's check is now.

## Related

- [rind's HOL Light proofs are ported to Lean](/quest/m5/verified/hol-light-to-lean.md) - moves rind's own HOL Light axioms to this epic's Lean generator when it ports them
- [No pinned theorem rests on hypotheses that cannot hold together](/quest/m4/verified/hypothesis-witnesses.md) - checks that the generated axioms' hypotheses can hold together
