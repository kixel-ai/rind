# [XL] armv7's Keccak-f[1600] is proven

## Goal

The integer and NEON permutations used by SHA-3 and ML-KEM on ARMv7 are proven against FIPS 202 and usable by their Lean construction proofs.

## Plan

- [Slice 1] `proofs/Rind/Armv7/Keccak.lean` proves the Aeneas translations of `interleave` and `deinterleave` against the even and odd bits of a FIPS 202 lane. It relates XOR, BIC and rotations to operations on those words and proves the elementwise conversions on lists of lanes.
- [Slice 2] `proofs/Rind/Armv7/KeccakRound.lean` proves the interleaved word equations of OpenSSL's integer round, including the rotations folded into BIC and EOR. `KeccakLoop.lean` proves the 24 constants, the loop over 12 round pairs and the little-endian buffer contents. Its `interleaved_spec` composes those results with Slice 1's elementwise conversions to obtain FIPS 202. A source check compares the table with the assembly directives when Lean elaborates the file.
- [Slice 3] `proofs/Rind/Armv7/KeccakNeon.lean` derives the D-register equations from OpenSSL's NEON round body, including the spills into the state buffer. It proves the 24 rounds against `keccak` and the wrapper's little-endian lane transfers and D8–D15 save and restore. `wrapper_spec` gives the FIPS 202 result and register preservation. Lean checks the entry, back edge, literal directives and Rust wrapper assembly at elaboration. Lake tracks both source files through `Armv7KeccakSource` so edits rerun the checks.
- Connect the release bytes of `KeccakF1600` to the permutation. Reuse the [AArch32 HOL Light work](https://github.com/kixel-ai/rind/pull/1308) for the literal loads, the two stack buffers, lanes 22–24 carried in r4–r9, the loop branch and the entry and return copies. Connect the FFI call and the two Rust array maps in `permute_int` to the Lean proofs.
- Connect the release bytes of `KeccakF1600_neon` and `keccak_f1600_neon` to Slice 3's equations on the AArch32 model, including instruction decoding, the scratch accesses, literal pointer, branches, stack frame and return. Check both implementations' byte spans, memory bounds and public traces.
- Restate the contracts in Lean and connect the ARMv7 dispatch to the shared permutation interfaces in `Rind/Keccak.lean` and `Rind/Portable/KeccakDispatch.lean`. Prove that the four-state and first-N wrappers apply the permutation to exactly the requested states. Compose with SHA-3 and the applicable ML-KEM proofs and record coverage once each construction's remaining contracts are proven.
  - Aeneas rejects the higher-ranked lifetime constraint in `for_each(permute_int)`. Try an indexed loop as in the portable backend, keeping the CPU check outside the loop and checking the generated code on both tiers.

## Related

- [ARMv7 ML-KEM-768](/quest/m3/verified-armv7/mlkem768.md) composes this permutation with the portable polynomial arithmetic, which `proofs/Rind/X86_64/MlKemPortable*.lean` prove, for ARMv7 key generation and decapsulation.
