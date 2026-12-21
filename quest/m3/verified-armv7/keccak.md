# [XL] armv7's Keccak-f[1600] is proven

## Goal

The integer and NEON permutations used by SHA-3 and ML-KEM on ARMv7 are proven against FIPS 202 and usable by their Lean construction proofs.

## Plan

- [Slice 1] `proofs/Rind/Armv7/Keccak.lean` proves the Aeneas translations of `interleave` and `deinterleave` against the even and odd bits of a FIPS 202 lane. It relates XOR, BIC and rotations to operations on those words and proves the elementwise conversions on lists of lanes.
- [Slice 2] `proofs/Rind/Armv7/KeccakRound.lean` proves the interleaved word equations of OpenSSL's integer round, including the rotations folded into BIC and EOR. `KeccakLoop.lean` proves the 24 constants, the loop over 12 round pairs and the little-endian buffer contents. Its `interleaved_spec` composes those results with Slice 1's elementwise conversions to obtain FIPS 202. A source check compares the table with the assembly directives when Lean elaborates the file.
- [Slice 3] `proofs/Rind/Armv7/KeccakNeon.lean` derives the D-register equations from OpenSSL's NEON round body, including the spills into the state buffer. It proves the 24 rounds against `keccak` and the wrapper's little-endian lane transfers and D8–D15 save and restore. `wrapper_spec` gives the FIPS 202 result and register preservation. Lean checks the entry, back edge, literal directives and Rust wrapper assembly at elaboration. Lake tracks both source files through `Armv7KeccakSource` so edits rerun the checks.
- [Slice 4] Done. In `proofs/hol-light/armv7/`, `keccak_f1600_int.ml` and `keccak_f1600_neon.ml` prove both release images directly against s2n-bignum's FIPS 202 `keccak 24` on the AArch32 model. They check public traces, literal loads, instruction and data bounds, stack use and AAPCS preservation independently of the Slice 2/3 equations.
- [Slice 5] Connect both assembly contracts to the Rust dispatch and SHA-3 and SHAKE proofs.
  - Extract a thin `asm_call!` wrapper for `keccak_f1600_int` in `rind/src/low/arm/keccak1600_armv4.rs`. Aeneas rejects the higher-ranked lifetime constraint in `for_each(permute_int)`. Replace both tiers' iterator chains with indexed loops, keeping the CPU check outside the loop. Check generated code on both tiers.
  - Extend `admin/hol-axioms-armv7` and `admin/hol-axioms-armv7.toml` to generate axioms for `keccak_f1600_neon` over `wordlist_from_memory (a,25)` and `keccak_f1600_int` over `keccak_int_state` on `[[u32; 2]; 25]`. Translate `keccak` and map `keccak_even` and `keccak_odd` to the two components of `splitLane`. Regenerate `proofs/hol-light/armv7/statements.json` and `proofs/Rind/Armv7/Generated/HolLight.lean`.
  - Prove `permute_int` using the generated integer axiom and Slice 1's conversion lemmas for both array maps, and `permute_neon` using the NEON axiom. Follow `Rind/Portable/KeccakDispatch.lean` to prove single-state dispatch against `Rind/Keccak.lean`. On both tiers prove `sha3_keccak4_f1600` permutes all four states and `sha3_keccak_nof4_f1600` permutes exactly the first N, preserving the rest.
  - Compose SHA-3 and SHAKE, pin the axioms and record coverage in `benchmarks/verified.toml` once the contracts are proven (`?` while the AArch32 model remains unaudited). The ARMv7 ML-KEM-768 quest below owns composition with ML-KEM across CPU tiers.
  - Unless the [ARMv7 Lean port](/quest/m3/verified/hol-light-to-lean-armv7.md) needs them, remove the superseded `KeccakRound.lean`, `KeccakLoop.lean`, `KeccakNeon.lean` and `Armv7KeccakSource.lean`, their library and `input_file` entries in `proofs/lakefile.toml` and the corresponding Lean cache inputs in `admin/prove`.

## Related

- [ARMv7 ML-KEM-768](/quest/m3/verified-armv7/mlkem768.md) composes this permutation with the portable polynomial arithmetic, which `proofs/Rind/X86_64/MlKemPortable*.lean` prove, for ARMv7 key generation and decapsulation.
