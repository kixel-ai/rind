# [XL] armv7's NEON ChaCha20 is proven

## Goal

`proofs/hol-light/armv7/chacha_armv4.ml` proves that `ChaCha20_ctr32_neon`, called in place on a buffer of at least 192 bytes as `low::arm::chacha_armv4::chacha20_ctr32` calls it, leaves the buffer the fork's RFC 8439 `chacha20_encrypt` under the key, the 32-bit block counter, and the nonce, from entry to return for a caller in A32 or T32, as `CHACHA20_CTR32_NOHW_SUBROUTINE_CORRECT` does for the integer routine.

## Plan

- The routine is about 540 instructions. Each pass of `.Lchacha_oop_neon` computes four blocks, three in NEON lanes and one in integer registers, interleaving their double rounds. `.Lchacha_tail_neon` handles the 192-, 128-, and 64-byte tails and the byte loop. `.Lchacha_break_neon` moves a remainder of 128 bytes or fewer onto the integer routine's frame and jumps into its loop, `.Lchacha_oop`, so `CHACHA_LOOP` should carry the proof from there.
- Reuse the existing extraction, `ChaCha20_ctr32_nohw-32..ChaCha20_ctr32_neon`, and the integer routine's byte and keystream lemmas (`chacha_bnum`, `chacha20_kbyte`, `CHACHA20_STATE_BNUM`, ...).
- Split the proof as the integer routine's is: a NEON double round over lanes, then the ten, the four-block step, the tails, and the handoff. State the output lemmas over abstract words and compose them with `AARCH32_BIGSTEP_TAC`, so no step reads a transfer at a symbolic `buf + 64 i`, which the model's nowrap check cannot split into a base and an offset.
- The prologue saves d8–d15 with `vstmdb sp!`, and `.Lchacha_break_neon` restores them before the handoff. Count them in the frame and name Q4–Q7 among the saved registers, as [the epic's README](/quest/m5/verified-armv7/README.md) says.
- Add any NEON instruction the model lacks with cosimulation cases, per [the AArch32 model notes](/thirdparty/s2n-bignum/RIND.md#rinds-aarch32-model).
- Update `low::arm::chacha_armv4`'s doc and `proofs/README.md` to say both routines are proven.
- If [the Lean composition](/quest/m5/verified-armv7/chacha20-poly1305/aead.md) has landed with the NEON routine's contract as a hypothesis, discharge it by restating this theorem as a Lean axiom, recorded in `Rind/Armv7/Axioms.lean`. Once the NEON Poly1305 contract is discharged too, add armv7's `benchmarks/verified.toml` entries, as the composition's plan says.

## Related

- [The ChaCha20 routines' constant time](/quest/m5/verified-armv7/chacha20-poly1305/constant-time.md) - the same routine's `_SAFE` theorem, which needs none of this proof's invariants
