# [L] Prove AArch64 eight-limb Montgomery squaring and dispatch in Lean

## Goal

Prove `__bn_sqr8x_mont` with its constant-time trace and `16k + 128` byte stack frame. Join all three paths under the current `BN_MUL_MONT_SUBROUTINE_CORRECT` hypotheses, including `2 ≤ k < 2^58`, the Montgomery inverse condition, 16-byte stack alignment, disjointness and return of 1.

## Plan

Generate `mul_mont_spec_generated` from the joined Lean theorem and keep the existing `mul_mont_spec` contract. Verify Linux and Apple bytes and rerun the existing `admin/prove vg` cosimulation before retiring the HOL Light path.

- Decided 2026-12-15 (afk, /quest-afk): extend `proofs/Rind/AssemblyAxiom.lean` with the AArch64 `BnMulMont` case for the joined theorem. The generic port registers the whole function for byte checks and cosimulation.
- Delete the HOL Light proof, its object catalog entry, its binding in `admin/hol-axioms-aarch64.toml`, and its statement snapshot.
- Remove the retired proof's entry in `admin/upstream-licenses.toml` and its bullet in `proofs/README.md`. Update the README's AArch64 RSA proof summary.
- Remove the AArch64 `bn_mul_mont` object-loading special case in `admin/hol-axioms` and its routine-specific translation logic once unused.
- Update the module and contract docstrings in `proofs/Rind/Aarch64/RsaMont.lean` to cite the joined Lean theorem. Regenerate `proofs/Rind/Aarch64/Generated/RsaMont.lean` with the replacement binding so the retired HOL Light citation goes away.
- Retire the AArch64 bignum migration tracker in the same PR.

Progress 2026-12-20. `Rind/Aarch64/BnSqr8xMont.lean` proves termination,
constant time, SP restoration and return of 1 from dispatch through both
square exits. `mul_row` proves the products of one eight-word block with
all later blocks, starting with the high seven words of its internal
triangle. `tail_row` joins cancellation to the product with the full modulus
through entry to `sqrTailBreak`. `short_row` gives the eight-limb result
including the carry flag at `sqrPost`. `BnSqr8xMath.lean` now records the
eight-word doubling identity, including its ninth carry, for the pending
within-block triangle proof. Each tracks scratch writes and the registers
needed across rows.

Remains. Prove the within-block triangle in `sqrOuter`, the stores and reloads
between rows, doubling and diagonal squares. Establish `RedInput` and carry the
reduction through `sqrTailBreak` (add the high scratch block and X30) across
rows. Prove both final subtractions and selections and the full memory and
ABI postconditions before joining dispatch and retiring HOL Light.
