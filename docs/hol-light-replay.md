# Can Lean replay s2n-bignum proofs?

**Keep the generated statement bridge.** The December 2026 experiment
checked individual HOL Light inferences and translated x86 definitions in
Lean and nanoda. Neither assembly proof reached Lean as a closed theorem.
Each full export exceeded the available 17.81 GB before reaching the
routine itself. Even the smaller proof depends on nearly six million
nodes, including basic and type definitions the prototype cannot reconstruct. Measuring
end-to-end Lean and nanoda cost would require a more complete importer.
Keep `admin/hol-axioms` and the existing proof marks.

## What crossed the boundary

The scratch embedding used Lean functions, `Prop` for HOL booleans and
Lean equality. It checked reflexivity, transitivity, application congruence,
abstraction by function extensionality, beta reduction, assumption, equality
modus ponens and deduction antisymmetry by propositional extensionality.
Term and type instantiation specialized universally quantified proofs, with
a nonemptiness premise for type instantiation. These are rule schemas.
They do not certify capture-avoiding substitution or hypothesis management
in an importer. Eta reduced definitionally, selection used
`Classical.epsilon_spec`, and successor on `Nat` witnessed an injection
missing zero. Nanoda allowed only `propext`, `Classical.choice` and
`Quot.sound`.

The exporter read typed HOL terms directly from the kernel. It recorded
the change in `definitions()` across the load of `x86/proofs/x86.ml`.
All 489 basic equations type-checked as separate Lean definitions. Each
right-hand side took its referenced constants as parameters, one per
name and type, and abstracted non-function types other than booleans.
This checks the shape of applications and binders. It does not link those
parameters to each other, reconstruct HOL type definitions, or prove that
an instruction implements the same state transition. It cannot replace
the x86 refinement work. Do not adopt a separate export path for
small lemmas or the ISA. The parameterized definitions can help inspect
types during Kraken work, but cannot ground an uncovered instruction.

For a negative control, interpret the outer universal quantifiers and
logical connectives in Lean, instantiate the abstract types with `Unit`,
and let `ensures` always return false. For P-256, make both
`ALL` and `nonoverlapping` true so the antecedent holds. Lean and nanoda
checked the negation of each specialized statement.
This is a counterexample to treating a parameterized statement as an
imported proof. It says nothing against the HOL theorem with its actual
definitions. Nanoda also rejected a damaged export in which a theorem's
proof was replaced by its type.

## Measurements

On azure-x64 (Linux x86-64), the inputs were rind's s2n-bignum fork
based on `aa59eba476b9f08fd1f09b6db5ede656f2f48eb0`, HOL Light
`a4e3638841f84c246c7fd58f092f1f2734a0514d`, Lean 4.36.0 and the
flake's nanoda 0.4.33 fork. The drivers assembled the Linux objects and
ran the x86 proofs through `BIGNUM_EQ_CORRECT` and
`P256_MONTJADD_CORRECT`, stopping before the subroutine wrappers.

The first native HOL process took 433.91 s and peaked at 475,784 KiB RSS,
including library startup, both proofs and tracing, excluding compilation.
Wrappers around the ten rules wrote a byte per successful call and the
typed conclusion of the first 4,096 calls in each load. The P-256 interval
includes its additional elliptic-curve libraries. These are load costs,
including unused tactic work. The byte stream alone cannot replay a proof.

| Load | Calls | Typed definitions or conclusion (bytes) | First 4,096 calls of load, typed conclusions and tags (bytes) |
| --- | ---: | ---: | ---: |
| x86.ml | 8,202,411 | 3,863,839 | 24,026,260 |
| bignum_eq | 1,414,448 | 11,246 | 54,534,063 |
| p256_montjadd | 383,511,504 | 27,124 | 5,294,973 |

A second run used HOL Light's [ProofTrace patch](https://github.com/jrh13/hol-light/tree/a4e3638841f84c246c7fd58f092f1f2734a0514d/ProofTrace)
with a streaming recorder. The native process took 358.44 s and peaked
at 482,796 KiB RSS. Both conclusions and the definition dump matched
the first run byte for byte. The recorder kept proof IDs out of
theorem comparison and left gaps for failed inferences. A backward
walk from each root counted shared nodes once. A forward pass verified that each
parent was present earlier and only the requested theorem remained
unreferenced. The graph contains inference dependencies, including
axioms and definitional extensions, without the terms and substitutions
needed for replay. Its serialized size is specific to this format
(one opcode and three 32-bit IDs per row).

| Root | Reachable nodes | Created during load | Graph bytes | Term / type instantiations |
| --- | ---: | ---: | ---: | ---: |
| BIGNUM_EQ_CORRECT | 5,996,756 | 768,446 | 77,957,828 | 1,312,826 / 309,830 |
| P256_MONTJADD_CORRECT | 118,594,624 | 112,201,769 | 1,541,730,112 | 34,379,351 / 5,063,079 |

Both slices start with a basic definition and end with equality
modus ponens. The fragment importer handles neither endpoint.
Even `BIGNUM_EQ_CORRECT` reaches
1,097 basic definitions, 53 results of type definitions and three
axioms. The ten rule schemas alone cannot reconstruct this environment.
The x86 basic definitions are themselves leaves in this graph. A proof
edge traversal cannot discover the meanings of constants in their bodies.

### Full export attempt

A third native run targeted each complete proof separately within one
HOL session. For each reachable ID, verify the opcode and parents against
the slice, then serialize the ID, ProofTrace rule with its operands
(including substitutions), hypotheses and conclusion together using
OCaml 5.5.2 `Marshal.to_bytes` with default flags. This preserves sharing
within a record only. Count the actual record lengths and discard the
bytes to avoid filling the shared filesystem. Stop each stream when it
exceeds the free space measured before the run (17,813,569,536 bytes).

| Root | Records serialized | Bytes at stop |
| --- | ---: | ---: |
| BIGNUM_EQ_CORRECT | 3,004,505 of 5,996,756 | 17,813,574,586 |
| P256_MONTJADD_CORRECT | 4,097,704 of 118,594,624 | 17,813,609,518 |

Both streams crossed that limit during `x86.ml`. Together they took
200.94 s and peaked at 413,692 KiB RSS, excluding compilation. These
are partial sizes for separate, uncompressed files. A consumer that
streams records or shares terms across steps could avoid this storage
cost. The experiment did not measure such a consumer.

### Lean and nanoda

Each row below is one fresh process per stage. Cells give wall seconds
and peak RSS in KiB from GNU time. `lean -o` elaborated the generated
module, `leanexport Module -- <roots>` wrote the indicated JSON bytes
including dependencies, and four-thread nanoda checked that stream.
The three rows with equalities add every reflexivity and beta
conclusion in each load sample to the definitions or parameterized
statement. These closed equalities replay by reflexivity or reduction.
The two controls measure the counterexamples above. A separate pass checked that every
requested root appeared in the export and enumerated its axiom declarations.

| Input | Lean s / KiB | Export s / KiB | Bytes | nanoda s / KiB |
| --- | ---: | ---: | ---: | ---: |
| Ten schemas and three axioms | 0.54 / 473016 | 1.45 / 726768 | 266061 | 0.02 / 3184 |
| x86 definitions | 8.06 / 861752 | 0.84 / 737136 | 3343359 | 0.04 / 7748 |
| x86 definitions + 913 equalities | 12.28 / 1136044 | 0.74 / 744928 | 4014493 | 0.07 / 9300 |
| bignum_eq statement + 800 equalities | 6.69 / 938984 | 0.61 / 739804 | 618051 | 0.01 / 3716 |
| P-256 statement + 790 equalities | 2.84 / 588040 | 0.70 / 726540 | 744752 | 0.02 / 3744 |
| bignum_eq proof fragments | 8.12 / 601776 | 1.64 / 728824 | 526357 | 0.05 / 3192 |
| P-256 proof fragments | 2.09 / 621428 | 0.82 / 733228 | 365060 | 0.02 / 3180 |
| bignum_eq control | 0.41 / 472200 | 1.01 / 725312 | 41291 | 0.01 / 2692 |
| P-256 control | 0.35 / 474620 | 0.78 / 728628 | 56649 | 0.01 / 2716 |

To sample the proofs themselves, restart the 4,096-call window at each
`_CORRECT` proof, intersect it with the reachable graph and replay closed
fragments. Take reflexivity and beta leaves, then transitivity and
application congruence only when both parents are already in the sample
and checked. Emit one theorem per maximal fragment. For `bignum_eq` this
checked 1,391 nodes in 513 fragments. For P-256 it checked 601 nodes
in 577 fragments.

These samples are deliberately bounded and biased toward simple steps.
Their costs cannot be multiplied by the graph size to predict a full
build. Full-root Lean and nanoda time and memory remain unknown. The
decision rests on the missing semantic links and the volume of proof
dependencies, without claiming a general resource limit for Lean.

## What would change the decision

Keep checking the upstream objects and proofs and regenerating the
[statement bindings](../proofs/docs/hol-light.md#axioms-generated-from-hol-light). Continue
Kraken refinement independently. Revisit replay if an importer can
share a typed term graph across the library, preserve polymorphic
instantiation and type definitions, and check a closed
`BIGNUM_EQ_CORRECT` against the same statement. Then measure the
incremental cost of P-256 with the shared library loaded, and prove how
the imported preconditions and machine state imply the wrapper contract
before removing a generated axiom.
