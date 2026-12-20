# [M] Generate the remaining hand-written Lean assembly bindings

## Goal

Check the Rust operands, layouts and results for hand-written assembly bindings against their source and Lean execution theorems. [The ABI quest](/quest/m1/foundations/unify-ffi-axioms.md) owns replacing routine axioms with shared ABI rules. This quest owns generating the bindings that still require hand review.

## Plan

- Decided 2026-12-20 (maintainer, /quest-run): Close the empty claim PR #2348 and record the real M1 prerequisites. Do not hold an empty draft or write GHASH/vpaes contracts against hand-models now.
- Decided 2026-12-17 (afk, /quest-afk): Preserve the generation work for the hand-written bindings after their conversion to ABI theorems. Never recreate retired routine axioms or their ledger groups.
- Generate the AArch64 eight-way AES-192-GCM bindings from `enc_correct` and `dec_correct`. Check that the Rust calls pass the blocks in place and their count times 128 as the length in bits.
- Generate the x86_64 VAES CBC decryption binding and any VAES update bindings still hand-written after the ABI migration. Keep the existing wrapper theorem names and make `admin/prove lean` reject drift in the generated files.
- Replace the remaining x86_64 `ManualLinked` entries for SSSE3 GHASH and vpaes with generated extern bindings. Check the GHASH table, block count and accumulator, and the vpaes key setup, block, CTR and CBC calls, including the in-place aliases and direction flag.

## Waiting

- quest: AArch64 8x AES-192-GCM bindings wait on `/quest/m1/foundations/simd-to-asm/aarch64-aes-gcm.md` stabilizing `rind/src/low/aarch64/aes_gcm.rs` and retiring `proofs/Rind/Aarch64/AesGcmModel.lean`.
- quest: x86_64 VAES CBC, VAES GCM update and SSSE3 GHASH bindings wait on `/quest/m1/foundations/simd-to-asm/x86-aes-gcm.md` retiring `proofs/Rind/X86_64/AesGcmModel.lean` (which holds `gcm_ghash_ssse3` and `VaesKernel.update`) and `/quest/m1/foundations/unify-ffi-axioms.md` moving `VaesUpdate.lean` off raw axioms.
- quest: x86_64 vpaes bindings wait on `/quest/m1/foundations/thin-rust-hand-models.md` thinning VPAES key setup and CBC around the raw assembly calls in `proofs/Rind/X86_64/VpaesModel.lean`.
