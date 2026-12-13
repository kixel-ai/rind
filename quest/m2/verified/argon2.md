# [M] Argon2id is proven

## Goal

Argon2id (RFC 9106) and its streaming BLAKE2b (`rind/src/mid/blake2b.rs`, `rind/src/mid/argon2.rs`, `rind/src/high/argon2.rs`) are formally proven in Lean via Aeneas on x86_64 and aarch64, earning `benchmarks/verified.toml`'s strict `✓` on Argon2id's reported rows.

## Plan

Rescoped 2026-12-11 (maintainer, `/quest-plan`): ✅ drop SPAKE2+ and OPAQUE from this quest because [remove-niche-protocols](/quest/m0/slim-down/remove-niche-protocols.md) removes both from `rind`, keeping Argon2id and BLAKE2b.

- **Argon2id and BLAKE2b (`rind/src/mid/blake2b.rs`, `rind/src/mid/argon2.rs`, `rind/src/high/argon2.rs`)**:
  - The shared proofs now cover streaming BLAKE2b through finalization, H₀ with the requested cost, both forms of H′, all seed blocks, scalar G, single matrix writes, and final lane XOR. The derive and verify proofs still use the extracted matrix fill, with explicit setup, allocation, comparison and wipe hypotheses.
  - ✅ [Maintainer decision](https://github.com/kixel-ai/rind/pull/1900#issuecomment-7675887398) — pass individual AVX2 register borrows to extract both rounds. Rejected extending the trusted model through these rounds. The paired x86_64 measurements found no regression.
  - The AVX2 proof now connects both extracted rounds and the quote-checked load and store loops to scalar G for Set and Xor. Prove AVX-512F, SSSE3 and NEON equivalent to the same G, including 32-bit products, wrapping adds, lane permutations and Set/Xor stores. Replace the opaque kernel, prove the independent address stream uses the rounded memory cost and supplies each reference, and carry matrix contents through all traversal loops. Complete the successful derive and verify proofs on both targets. The data-dependent reference word after pass zero's first two slices retains its existing declassification.
- Pin top-level Argon2id theorems in `proofs/Rind/{X86_64,Aarch64}/Axioms.lean`, document Argon2id in `proofs/README.md`, and add `benchmarks/verified.toml` entries for the existing Argon2id `admin/bench-report` `OPERATIONS` rows.
