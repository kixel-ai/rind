# [L] The NIST, hash and Argon2 pin files check their hypotheses

## Goal

Every theorem pinned in the auxiliary Lean pin files has a checked joint instance of all its premises. A contradictory premise fails the build even when the theorem's axiom list is unchanged.

## Plan

Decided 2026-12-14 (afk, /quest-afk): track the separate NIST, hash and Argon2 roots separately from the five top-level architecture files’ `#print axioms` checks. Keep the correctness announcement gated on this work.

- [The architecture witness review](https://github.com/kixel-ai/rind/pull/1448) found 58 additional pins in `proofs/Rind/Armv7/Nist/Axioms.lean`, 11 each in `Rind/{X86_64,Aarch64,Portable,Mcu}/HashAxioms.lean`, and 14 in `Rind/Argon2/Axioms.lean`. Cover the pins present when this lands, keeping each axiom guard.
- Import `Rind.HypothesisWitness` and enable `rind.requireWitness` in each file. Reuse the architecture fixtures for the hash contracts and concrete operands for NIST arithmetic, including the range premise of `reduce_spec`. Share fixtures below the pins to avoid import cycles.
- Replace Argon2's `System.Platform.numBits = 64` premises with the actual word and indexing bounds on the arguments to `reference_spec`, `fill_spec` and the traversal proofs. Preserve the 64-bit domain and exhibit a legal memory layout and traversal. Keep opaque return facts and any extra witness axioms individually pinned.
- Check that each file rejects a missing witness, then replay all six modules with `admin/prove lean`.
