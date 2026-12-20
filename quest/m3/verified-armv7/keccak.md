# [XL] armv7's Keccak-f[1600] is proven

## Goal

The integer and NEON permutations used by SHA-3 and ML-KEM on ARMv7 are proven against FIPS 202 and usable by their Lean construction proofs.

## Plan

- [Slice 1] `proofs/Rind/Armv7/Keccak.lean` proves the Aeneas translations of `interleave` and `deinterleave` against the even and odd bits of a FIPS 202 lane. It relates XOR, BIC and rotations to operations on those words and proves the elementwise conversions on lists of lanes.
- Prove OpenSSL's integer `KeccakF1600` against the shared permutation spec. Check the round constants in the release bytes, then compose the round steps and 24-round loop with the byte-array entry and return. Connect the two Rust array maps in `permute_int` to the lane proofs.
- Prove `KeccakF1600_neon` on D0–D24 and compose the wrapper's lane loads and stores and its D8–D15 save and restore. Check both implementations' byte spans, memory bounds, and public traces.
- Restate the contracts in Lean and connect the ARMv7 dispatch to the shared permutation interfaces in `Rind/Keccak.lean` and `Rind/Portable/KeccakDispatch.lean`. Prove that the four-state and first-N wrappers apply the permutation to exactly the requested states. Compose with SHA-3 and the applicable ML-KEM proofs and record coverage once each construction's remaining contracts are proven.
  - Aeneas rejects the higher-ranked lifetime constraint in `for_each(permute_int)`. Try an indexed loop as in the portable backend, keeping the CPU check outside the loop and checking the generated code on both tiers.

## Related

- [ARMv7 ML-KEM-768](/quest/m3/verified-armv7/mlkem768.md) composes this permutation with the portable polynomial arithmetic, which `proofs/Rind/X86_64/MlKemPortable*.lean` prove, for ARMv7 key generation and decapsulation.
