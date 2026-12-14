# [L] The NIST, RSA, hash and Argon2 pin files check their hypotheses

## Goal

Every theorem pinned in the auxiliary Lean pin files has a checked joint instance of all its premises. A contradictory premise fails the build even when the theorem's axiom list is unchanged.

## Plan

Decided 2026-12-14 (afk, /quest-afk): track the NIST, RSA, hash and Argon2 roots separately from the five top-level architecture files’ `#print axioms` checks. Keep the correctness announcement gated on this work.

- [The architecture witness review](https://github.com/kixel-ai/rind/pull/1448) found 58 additional pins in `proofs/Rind/Armv7/Nist/Axioms.lean`, 11 each in `Rind/{X86_64,Aarch64,Portable,Mcu}/HashAxioms.lean`, and, after [the Argon2 proofs](https://github.com/kixel-ai/rind/pull/1900), 53 in `Rind/Argon2/Axioms.lean` and 20 across the four Argon2 SIMD pin files. Cover the pins present when this lands, keeping each axiom guard.
- [ARMv7 Montgomery verification](https://github.com/kixel-ai/rind/pull/1355) added 14 pins in `Rind/Armv7/Rsa/Axioms.lean`. Reuse the portable RSA loader fixtures, ARMv7’s `mont_products` and a message that fits a 32-bit slice.
- Import `Rind.HypothesisWitness` and enable `rind.requireWitness` in each file. Reuse the architecture fixtures for the hash contracts and concrete operands for NIST arithmetic, including the range premise of `reduce_spec`. Share fixtures below the pins to avoid import cycles.
- Reuse the architecture witnesses’ legal Argon2 cost and index bounds to exhibit a legal memory layout and traversal for `reference_spec`, `fill_spec` and `traversal_spec`. Keep opaque return facts and any extra witness axioms individually pinned.
- Check that each file rejects a missing witness, then replay the affected modules with `admin/prove lean`.
