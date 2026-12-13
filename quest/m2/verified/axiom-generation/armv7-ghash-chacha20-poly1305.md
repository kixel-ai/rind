# [L] Generate armv7's Poly1305 axioms

## Goal

Generate the three hand axioms in `proofs/Rind/Armv7/Poly1305Asm.lean`
(`square_spec`, `addmulmod_spec`, and `neon2_blocks_spec`) from checked
wrapper-shaped HOL Light theorems in `proofs/hol-light/armv7/poly1305_arm.ml`.
Keep the existing Lean theorem names and move their axiom pins and ledger
entries to the generated group.

## Plan

[PR 1883](https://github.com/kixel-ai/rind/pull/1883) carries the four GHASH
and two ChaCha20 contracts. Poly1305 still needs the following work.

- Compose `OPENSSL_POLY1305_NEON2_ADDMULMOD_CORRECT` with
  `POLY1305_ADDMUL26` in HOL Light. The wrapper corollary should expose
  the 27-bit output bound and the congruence for each lane.
- Compose `OPENSSL_POLY1305_NEON2_BLOCKS_CORRECT` with `POLY1305_LENGTH`
  and `POLY1305_RUN_FIELD` in HOL Light. Bind the message as bytes,
  expose the accumulator field value and returned length, and show
  that the saved registers and realigned scratch fit one fixed frame
  below SP. Document the AAPCS public-interface requirement for
  8-byte stack alignment before dropping that machine premise.
- Extend `Binding.direct` to check the live limbs and alignment of
  `Fe1305x2`, the two-element power table, `ZERO`, the repeated
  operands in `square`, the in-place output in `addmulmod`, and the
  return from `neon2_blocks`.
- Replay the Poly1305 proof unit, regenerate the statements and Lean
  module, and build the Poly1305 consumers and axiom ledger. Keep the
  existing restatements until their replacements build from the
  generated contracts.

## Related

- [Lean port](/quest/m3/verified/hol-light-to-lean-armv7.md)
