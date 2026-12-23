# [M] Bind aarch64 AES block, key setup, inversion, CTR and CBC to proven assembly

## Goal

Replace the result-restating computing hand models for crypto-extension AES block encryption/decryption, forward key expansion, inverse key schedule conversion, CTR8, and CBC encryption/decryption in `proofs/Rind/Aarch64/Aes/FunsExternal.lean` (`encBlock`, `decBlock`, `ctrChunks`, `aes{128,192,256}_expand`, `invertKeys`, `cbcBlocks`/`cbcArgs`/`cbcApply`, and their `low.aarch64.aes*` aliases) with opaque adapters bound to the already-proven assembly entry states (`Rind.Aarch64.AesBlock`, `Rind.Aarch64.AesCtr8`, `Rind.Aarch64.AesCbc`, and their `SailCall`/`SailContract` lifts) using the generic `Aapcs64` `CallDesc` descriptor from [generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md) (avoiding authoring another bespoke `*Binding.lean` file)—with zero performance regression beyond `AGENTS.md`'s 3% speed budget.

## Plan

Decided 2026-12-22 (maintainer, [PR #2527](https://github.com/kixel-ai/rind/pull/2527#issuecomment-7956171276)): ✅ replace `Aarch64/Aes/FunsExternal.lean`'s result-restating definitions for aarch64 AES block, key setup, inversion, CTR, and CBC with opaque assembly bindings (as Slice 12 did for VPAES) rather than only listing them as computing hand models, within `AGENTS.md`'s 3% speed budget (rejected: only listing them; splitting modules into separate files; Close).

Ownership check against adjacent quests (2026-12-22):
- [simd-to-asm/aarch64-aes-gcm](/quest/m1/foundations/simd-to-asm/aarch64-aes-gcm.md) moved AES single-block, inversion, forward key expansion, CTR8, and CBC to `naked_asm!` routines proven in `AesBlock.lean`, `AesCtr8.lean`, and `AesCbc.lean`, and [its last slice](https://github.com/kixel-ai/rind/pull/2539) did the same for the short AES-GCM path. What is left there is speed on Apple M5, not these definitions.
- [unify-ffi-axioms](/quest/m1/foundations/unify-ffi-axioms.md) replaces existing per-routine FFI axioms (VG bridges, comparison, SHA-2, VAES updates) with closed family rules; it does not cover `Aarch64/Aes/FunsExternal.lean`'s result-restating Rust definitions.
- This quest is the sole owner of replacing those definitions in `proofs/Rind/Aarch64/Aes/FunsExternal.lean` with opaque adapters bound to the assembly entry state.

Steps:
- Declare opaque adapters in `proofs/Rind/Aarch64/Aes/AssemblyExternal.lean` (or keep them opaque in `Aarch64/Aes/FunsExternal.lean`) for `aes{128,192,256}_{block_asm,block_dec_asm,expand,invert_asm,ctr8,cbc_encrypt,cbc_decrypt}`, deleting `encBlock` (`:406`), `decBlock` (`:411`), `ctrChunks` (`:421-428`), `aes{128,192,256}_expand` (`:671-687`), `invertKeys` (`:690-697`), and `cbcBlocks`/`cbcArgs`/`cbcApply` (`:700-725`) from `proofs/Rind/Aarch64/Aes/FunsExternal.lean`.
- Bind each opaque adapter to its `naked_asm!` entry state and register/memory postcondition via a ~5-line `Aapcs64` `CallDesc` descriptor (from [generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md), or if started before `CallDesc` lands, with `#check_spec_boundary` entry and output satisfiability witnesses per [abi-axiom-satisfiability](/quest/m1/foundations/abi-axiom-satisfiability.md)), connecting the translated callers directly to the proven theorems in `Rind.Aarch64.AesBlock`, `Rind.Aarch64.AesCtr8`, and `Rind.Aarch64.AesCbc` and targeting their `SailCall`/`SailContract` lifts (`AesCtr8Sail`, `AesCbcSail`, `AesCbcDecSail`). Keep the Rust `naked_asm!` kernels and `MaybeUninit` `#[inline(never)]` expand wrappers unchanged unless a minimal quote-checked helper split is needed (keeping any shim minimal for `HUMAN_REVIEWED_FOUNDATIONS`, and verifying paired Neoverse/Apple benchmarks stay within 3% if any Rust changes).
- Register every new family `aapcs64_call` / `CallDesc` binding under `#check_spec_boundary` (with entry and output satisfiability witnesses) in `Rind.Aarch64.AssemblyBoundary`, update `proofs/allowed-axioms.jsonl` and `admin/prove` quote checks, and remove these declarations from `per-target-spec-glue`'s computing hand-model list if already listed.
- Verify with `admin/prove quotes`, `admin/prove lean --changed=origin/main` (covering `Aarch64` AES, CBC, CTR, GCM, KW, and `Axioms`), `admin/ledger`, and `just ci`.

## Role

- advice - designing sound AAPCS64 assembly bindings connecting Aeneas opaque adapters to `RindIsa`/Sail machine proofs requires careful TCB hygiene

## Hosts

- linux - `admin/prove lean` replays the proofs on Linux (`azure-arm` or `azure-x64`)

## Related

- [Thin non-SIMD LLM-written Rust hand-models and fuzz remaining models against Rust](/quest/m1/foundations/thin-rust-hand-models.md) - parent hand-model thinning effort (Slice 12 established the VPAES binding pattern)
- [Classify per-target spec glue and computing hand models under the unified inventory](/quest/m1/foundations/per-target-spec-glue.md) - classifies these definitions as computing hand models until this quest retires them
- [Regain the AES-CBC decryption and key unwrapping speed the aarch64 assembly cost on Apple M5](/quest/m1/foundations/simd-to-asm/aarch64-aes-gcm.md) - proved the underlying `AesBlock`, `AesCtr8`, and `AesCbc` assembly kernels
- [Share closed ABI axioms by calling convention and assembly family](/quest/m1/foundations/unify-ffi-axioms.md) - establishes the closed `aapcs64_call` per-family axiom convention
- [Replace bespoke ABI bindings with one generic calling-convention descriptor per architecture](/quest/m1/foundations/generic-abi-descriptor.md) - supplies the generic `Aapcs64` `CallDesc` descriptor so no new bespoke `*Binding.lean` file is authored
- [Prove every *Linked ABI constructor satisfiable and fix copyrow bounds](/quest/m1/foundations/abi-axiom-satisfiability.md) - requires `#check_spec_boundary` entry and output satisfiability witnesses
