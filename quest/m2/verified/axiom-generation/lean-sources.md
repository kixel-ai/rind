# [M] Generate the remaining hand-written Lean assembly bindings

## Goal

Check the Rust operands, layouts and results for hand-written assembly bindings against their source and Lean execution theorems. [The ABI quest](/quest/m1/foundations/unify-ffi-axioms.md) owns replacing routine axioms with shared ABI rules. This quest owns generating the bindings that still require hand review.

## Plan

- Decided 2026-12-17 (afk, /quest-afk): Preserve the generation work for the hand-written bindings after their conversion to ABI theorems. Never recreate retired routine axioms or their ledger groups.
- Extend `#assembly_axiom` and `admin/assembly-wrapper-bindings` to generate the two AArch64 aws-lc ChaCha20-Poly1305 bindings. Check the aliased slice, AAD, key, zero counter, nonce and the tag read back from the first 16 bytes of `Data`.
- Generate the x86_64 `one_pass` binding from the four SSE4.1 and AVX2 execution proofs. Check the Rust selection by direction and AVX2, the aliased input and output, the key, zero counter and nonce in `Data`, and the little-endian tag in rdx:rax.
- Generate the AArch64 eight-way AES-192-GCM bindings from `enc_correct` and `dec_correct`. Check that the Rust calls pass the blocks in place and their count times 128 as the length in bits.
- Generate the x86_64 VAES CBC decryption binding and any VAES update bindings still hand-written after the ABI migration. Keep the existing wrapper theorem names and make `admin/prove lean` reject drift in the generated files.
- Replace the remaining x86_64 `ManualLinked` entries for SSSE3 GHASH and vpaes with generated extern bindings. Check the GHASH table, block count and accumulator, and the vpaes key setup, block, CTR and CBC calls, including the in-place aliases and direction flag.
