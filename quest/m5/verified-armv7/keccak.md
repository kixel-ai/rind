# [XL] armv7's Keccak-f[1600] is proven

## Goal

The integer and NEON permutations used by SHA-3 and ML-KEM on ARMv7 are proven against FIPS 202 and usable by their Lean construction proofs.

## Plan

- Build on the byte anchors, iota table lemmas, and first round theorem in `proofs/hol-light/armv7/keccak_f1600_int.ml`. Prove the second round, compose both across the 24-round loop, and prove the interleaved byte-array entry and return. Check the full call's public trace and memory bounds.
- Build on the 24-round NEON register theorem in `proofs/hol-light/armv7/keccak_f1600_neon.ml`. Prove the wrapper's lane loads and stores and its D8–D15 save and restore. Compose the round's trace lemma to check the full call's public trace and memory bounds.
- Restate the contracts in Lean and connect the ARMv7 dispatch to the shared permutation interfaces in `Rind/Keccak.lean` and `Rind/Portable/KeccakDispatch.lean`. Prove that the four-state and first-N wrappers apply the permutation to exactly the requested states. Compose with SHA-3 and SHAKE and record coverage once their contracts are checked.

## Related

- [ARMv7 ML-KEM-768 composition](https://github.com/kixel-ai/rind/issues/1378) needs the sponge theorems and [ML-KEM's portable arithmetic](/quest/m4/verified/mlkem-portable.md).
