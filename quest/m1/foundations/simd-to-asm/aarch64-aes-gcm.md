# [L] Replace aarch64 Rust AES, CBC, CTR, AES-GCM, and GHASH intrinsics with assembly

## Goal

`rind/src/low/aarch64/{aes,aes_cbc,aes_ctr,aes_gcm,ghash}.rs` and the `uint8x16_t` key wrappers in `aes128_gcm_*.rs`, `aes256_gcm_*.rs`, and `aes_gcm_vg.rs` use no `core::arch` SIMD intrinsics or `uint8x16_t` struct fields: every SIMD AES/GHASH kernel runs assembly checked by `admin/prove bytes` with Lean functional and leakage proofs on the `ArmPilot`/Sail-grounded AArch64 ISA layer, Aeneas translates the Rust wrappers cleanly over aligned `[u8; 16]` / `[u64; 2]` arrays, and `proofs/Rind/Aarch64/AesGcmModel.lean` is deleted from `admin/lean_foundations.py` within `AGENTS.md`'s 3% speed budget.

## Plan

Decided 2026-12-18 (maintainer, `/quest-plan`): ✅ prefer audited upstream assembly (`s2n-bignum`, `aws-lc`) within the 3% speed budget, write minimal new `global_asm!` / `.s` routines only for gaps, and land in parallel with `armpilot-discharge-vg` (rejected: keeping Rust intrinsics with SymCrypt axioms; Lean-generator-only emission; gating on ISA grounding first).

- Replace `uint8x16_t` round-key and GHASH-table fields across `aes.rs`, `aes_cbc.rs`, `aes_ctr.rs`, `aes_gcm.rs`, `ghash.rs`, `aes{128,256}_gcm_{enc,dec}*.rs`, and `aes_gcm_vg.rs` with aligned `[u8; 16]` / `[u64; 2]` arrays so Aeneas translates the key/dispatch wrappers without `Neon.lean` types.
- Reuse audited `s2n-bignum` (`aes128_gcm_*`, `aes256_gcm_*`) and `aws-lc` (`ghash_neon_armv8`, `aes_gcm/{enc,dec}192`) assembly wherever it meets the 3% speed budget, and replace the remaining crypto-extension AES key schedule, CBC, CTR, PMULL GHASH (`one_block`, `eight_blocks`, `short`, `Aggregate`), and NEON fallback wrappers with minimal `global_asm!` routines (Linux + Apple symbol conventions).
- Prove functional correctness (against Vale's FIPS 197 and `Rind.GhashSpec`) and leakage contracts for every newly added routine in Lean using instruction forms covered by `ArmPilot` Sail refinement, and verify with `admin/prove bytes`, `admin/prove lean`, `admin/ctgrind`, `admin/ct-qemu`, and `admin/ct-vartime`.
- Delete `proofs/Rind/Aarch64/AesGcmModel.lean` and remove it from `admin/lean_foundations.py`, `admin/prove`, and `proofs/README.md`.
- Run paired `swole` benchmarks on Apple silicon and Neoverse across AES-GCM, AES-CTR, AES-CBC, and QUIC header protection to confirm no >3% regression.

## Related

- [Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement](/quest/m1/foundations/armpilot-discharge-vg.md) - grounds the AArch64 Lean ISA semantics for `✓`
- [Unroll aarch64 AES-GCM short() four blocks at a time](/quest/m5/speed/aarch64-aes-gcm-short-4x.md) - coordinates the short-message aarch64 AES-GCM hot path


The first ABI slice is landed. AES-128/192/256 encryption and decryption key schedules now store round keys as aligned byte arrays, and the intrinsic kernels load vectors only at their local boundary. CBC, CTR, and short AES-GCM wrappers consume the byte-array round-key representation. PMULL GHASH tables now store aligned `[u64; 2]` entries, with local vector conversion in the PMULL kernels. Stitched AES-GCM and AES-192 assembly entry points consume array pointers. The VG AES-192 context expands byte-array round keys without a `uint8x16_t` wrapper. The remaining work is the intrinsic-kernel replacement with ArmPilot/Sail-grounded assembly proofs, deletion of `AesGcmModel.lean`, proof-byte registration, ctgrind/QEMU validation, and paired AArch64 benchmarks.
