# [M] Bind aarch64 AES block, key setup, inversion, CTR and CBC to proven assembly

## Goal

Replace the result-restating computing hand models for crypto-extension AES block encryption/decryption, forward key expansion, inverse key schedule conversion, CTR8, and CBC encryption/decryption in `proofs/Rind/Aarch64/Aes/FunsExternal.lean` (`encBlock`, `decBlock`, `ctrChunks`, `aes{128,192,256}_expand`, `invertKeys`, `cbcBlocks`/`cbcArgs`/`cbcApply`, and their `low.aarch64.aes*` aliases) with opaque adapters bound to the already-proven assembly entry states (`Rind.Aarch64.AesBlock`, `Rind.Aarch64.AesCtr8`, `Rind.Aarch64.AesCbc`) under closed `aapcs64_call` family axioms—following [thin-rust-hand-models](/quest/m1/foundations/thin-rust-hand-models.md)'s twelfth slice ([PR #2438](https://github.com/kixel-ai/rind/pull/2438)) for VPAES—with zero performance regression beyond `AGENTS.md`'s 3% speed budget.

## Plan

Decided 2026-12-22 (maintainer, [PR #2527](https://github.com/kixel-ai/rind/pull/2527#issuecomment-7956171276)): ✅ replace `Aarch64/Aes/FunsExternal.lean`'s result-restating definitions for aarch64 AES block, key setup, inversion, CTR, and CBC with opaque assembly bindings (as Slice 12 did for VPAES) rather than only listing them as computing hand models, within `AGENTS.md`'s 3% speed budget (rejected: only listing them; splitting modules into separate files; Close).

Ownership check against adjacent quests (2026-12-22):
- [simd-to-asm/aarch64-aes-gcm](/quest/m1/foundations/simd-to-asm/aarch64-aes-gcm.md) (and draft [PR #2539](https://github.com/kixel-ai/rind/pull/2539), which touches only `rind/src/low/aarch64/{aes,aes_gcm,aes_gcm_short,ghash,mod}.rs`, `abi.rs`, and `ct_equal.rs`) already moved AES single-block, inversion, forward key expansion, CTR8, and CBC to `naked_asm!` routines proven in `AesBlock.lean`, `AesCtr8.lean`, and `AesCbc.lean`; its remaining work is replacing the short AES-GCM, PMULL GHASH, and NEON fallback intrinsics and retiring `AesGcmModel.lean`. It does not touch `proofs/Rind/Aarch64/Aes/FunsExternal.lean`.
- [unify-ffi-axioms](/quest/m1/foundations/unify-ffi-axioms.md) replaces existing per-routine FFI axioms (VG bridges, comparison, SHA-2, VAES updates, P448) with closed family rules; it does not cover `Aarch64/Aes/FunsExternal.lean`'s result-restating Rust definitions.
- This quest is the sole owner of replacing those definitions in `proofs/Rind/Aarch64/Aes/FunsExternal.lean` with opaque adapters bound to the assembly entry state.

Steps:
- Declare opaque adapters in `proofs/Rind/Aarch64/Aes/AssemblyExternal.lean` (or keep them opaque in `Aarch64/Aes/FunsExternal.lean`) for `aes{128,192,256}_{block_asm,block_dec_asm,expand,invert_asm,ctr8,cbc_encrypt,cbc_decrypt}`, deleting `encBlock` (`:406`), `decBlock` (`:411`), `ctrChunks` (`:421-428`), `aes{128,192,256}_expand` (`:671-687`), `invertKeys` (`:690-697`), and `cbcBlocks`/`cbcArgs`/`cbcApply` (`:700-725`) from `proofs/Rind/Aarch64/Aes/FunsExternal.lean`.
- Bind each opaque adapter to its `naked_asm!` entry state and register/memory postcondition under a closed per-family `aapcs64_call` axiom (following `proofs/Rind/Aarch64/VpaesBinding.lean` and `VpaesFfi.lean` from Slice 12), connecting the translated callers directly to the proven theorems in `Rind.Aarch64.AesBlock`, `Rind.Aarch64.AesCtr8`, and `Rind.Aarch64.AesCbc` (and their Sail-grounded lifts where present). Keep the Rust `naked_asm!` kernels and `MaybeUninit` `#[inline(never)]` expand wrappers unchanged unless a trivial quote-checked helper split is needed (and if any Rust changes, verify paired Neoverse/Apple benchmarks stay within 3%).
- Register any new family `aapcs64_call` axiom under `#check_spec_boundary` in `Rind.Aarch64.AssemblyBoundary`, update `proofs/allowed-axioms.jsonl` and `admin/prove` quote checks, and remove these declarations from `per-target-spec-glue`'s computing hand-model list if already listed.
- Verify with `admin/prove quotes`, `admin/prove lean --changed=origin/main` (covering `Aarch64` AES, CBC, CTR, GCM, KW, and `Axioms`), `admin/ledger`, and `just ci`.

## Role

- advice - designing sound AAPCS64 assembly bindings connecting Aeneas opaque adapters to `RindIsa`/Sail machine proofs requires careful TCB hygiene

## Hosts

- linux - `admin/prove lean` replays the proofs on Linux (`azure-arm` or `azure-x64`)

## Related

- [Thin non-SIMD LLM-written Rust hand-models and fuzz remaining models against Rust](/quest/m1/foundations/thin-rust-hand-models.md) - parent hand-model thinning effort (Slice 12 established the VPAES binding pattern)
- [Classify per-target spec glue and computing hand models under the unified inventory](/quest/m1/foundations/per-target-spec-glue.md) - classifies these definitions as computing hand models until this quest retires them
- [Replace aarch64 Rust AES, CBC, CTR, AES-GCM, and GHASH intrinsics with assembly](/quest/m1/foundations/simd-to-asm/aarch64-aes-gcm.md) - proved the underlying `AesBlock`, `AesCtr8`, and `AesCbc` assembly kernels
- [Share closed ABI axioms by calling convention and assembly family](/quest/m1/foundations/unify-ffi-axioms.md) - establishes the closed `aapcs64_call` per-family axiom convention
