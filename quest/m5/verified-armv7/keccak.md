# [XL] armv7's Keccak-f[1600] is proven

## Goal

The integer and NEON permutations used by SHA-3 and ML-KEM on ARMv7 are proven against FIPS 202 and usable by their Lean construction proofs.

## Plan

- Check the full integer call's public trace and memory bounds in `proofs/hol-light/armv7/keccak_f1600_int.ml`, including all 12 round pairs and the 496-byte frame.
- Restate the contracts in Lean and connect the ARMv7 dispatch to the shared permutation interfaces in `Rind/Keccak.lean` and `Rind/Portable/KeccakDispatch.lean`. Prove that the four-state and first-N wrappers apply the permutation to exactly the requested states. Compose with SHA-3 and SHAKE and record coverage once their contracts are checked.

## Related

- [ARMv7 ML-KEM-768 composition](https://github.com/kixel-ai/rind/issues/1378) needs the sponge theorems and [ML-KEM's portable arithmetic](/quest/m4/verified/mlkem-portable.md).
