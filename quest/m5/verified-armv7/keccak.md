# [XL] armv7's Keccak-f[1600] is proven

## Goal

The integer and NEON permutations used by SHA-3 and ML-KEM on ARMv7 are proven against FIPS 202 and usable by their Lean construction proofs.

## Plan

- Restate the checked ARMv7 assembly contracts in Lean and connect the production dispatch to the shared permutation interfaces in `Rind/Keccak.lean` and `Rind/Portable/KeccakDispatch.lean`. Prove that the four-state and first-N wrappers apply the permutation to exactly the requested states. Compose with SHA-3 and SHAKE and record coverage once their contracts are checked.

**Dispatch** (maintainer, 2026-12-04) ✅ Measure the indexed rewrite against the current array maps and iterators with SHA-3 and SHAKE on native AArch32, with NEON enabled and disabled. Use the indexed loops if both paths reach parity. If they regress, preserve the Rust dispatch and source-check its Lean model. [Decision](https://github.com/kixel-ai/rind/pull/1308#issuecomment-7405120596)

## Related

- [ARMv7 ML-KEM-768 composition](https://github.com/kixel-ai/rind/issues/1378) needs the sponge theorems and [ML-KEM's portable arithmetic](/quest/m4/verified/mlkem-portable.md).
