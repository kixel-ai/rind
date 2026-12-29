# [M] Replace x86_64 AVX-512 AES-GCM, VAES wrappers, and GHASH intrinsics with assembly

## Goal

Replace the remaining x86_64 AVX-512 AES-GCM (`_cipher_avx512`, `by16`, `_mul_tail`, `Counter512`, `RoundKeys512`, `round_keys_512`, `broadcast_block`), `aes_gcm_vaes.rs` SIMD wrappers (`cipher`, `update_{enc,dec}_{avx2,avx512}`, `State`, `add_to_counter`), and GHASH (512-bit loop and `load_partial`'s store in `rind/src/low/x86_64/ghash.rs`) `core::arch` SIMD intrinsics with proven assembly or Aeneas-translated wrappers bound via `SysV` `CallDesc` and `#check_spec_boundary` satisfiability witnesses; delete `proofs/Rind/X86_64/GhashModel.lean`, retire all AVX-512 and `aes_gcm_vaes.rs` definitions from `proofs/Rind/X86_64/AesGcmModel.lean` (deleting `AesGcmModel.lean` whole if both siblings have already retired its other definitions), and retire `LazyVgKey` / `VgAesGcmModel.lean` if not already deleted by [drop-x86-64-under-20pct](/quest/m0/proof-speed/prune-vg-proofs/drop-x86-64-under-20pct.md) — keeping all published `docs/benchmarks.md` rows within `AGENTS.md`'s 20% threshold.

Non-goals: AES-NI CTR/block Slice 4 and `#3038` cleanup (owned by [x86-aes-gcm](/quest/m1/foundations/simd-to-asm/x86-aes-gcm.md)), the SSSE3/bitsliced `composed` loop (owned by [x86-aes-gcm-composed](/quest/m1/foundations/simd-to-asm/x86-aes-gcm-composed.md)), or retiring `VaesInitBinding.lean` (owned by [generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md)).

## Plan

Split from [x86-aes-gcm](/quest/m1/foundations/simd-to-asm/x86-aes-gcm.md) on 2026-12-28 (`/quest-plan` parallel-unblocking audit) so AVX-512 AES-GCM/GHASH and `aes_gcm_vaes.rs` wrapper work runs in parallel with [PR #2946](https://github.com/kixel-ai/rind/pull/2946) without leaving any `AesGcmModel.lean` definitions unowned.

- Replace the remaining 512-bit GHASH loop and `load_partial` store intrinsics in `rind/src/low/x86_64/ghash.rs`, the AVX-512 AES-GCM kernels (`_cipher_avx512`, `by16`, `_mul_tail`, `Counter512`, `RoundKeys512`, `round_keys_512`, `broadcast_block`), and the SIMD-intrinsic wrappers in `rind/src/low/x86_64/aes_gcm_vaes.rs` (`cipher`, `update_{enc,dec}_{avx2,avx512}`, `State`, `add_to_counter`) with minimal `global_asm!` / `.s` routines (SysV + Win64 ABI via `admin/parse-asm` / `rind-asm`) and Aeneas-translated aligned byte/word wrappers bound via `SysV` `CallDesc` with `#check_spec_boundary` satisfiability witnesses.
- Prove functional correctness (against Vale's FIPS 197 and `Rind.GhashSpec`) and leakage contracts in Lean, wiring `admin/prove bytes`, `admin/apple-bytes`, `admin/ctgrind`, `admin/ct-sde`, and `admin/ct-vartime`.
- Delete `proofs/Rind/X86_64/GhashModel.lean` and remove all AVX-512 and `aes_gcm_vaes.rs` definitions/quotes from `proofs/Rind/X86_64/AesGcmModel.lean` (deleting `AesGcmModel.lean` whole from `admin/lean_foundations.py` if [x86-aes-gcm](/quest/m1/foundations/simd-to-asm/x86-aes-gcm.md) and [x86-aes-gcm-composed](/quest/m1/foundations/simd-to-asm/x86-aes-gcm-composed.md) have already retired the rest). Isolate `LazyVgKey` to retire `VgAesGcmModel.lean` only if [drop-x86-64-under-20pct](/quest/m0/proof-speed/prune-vg-proofs/drop-x86-64-under-20pct.md) has not already deleted `aes_gcm_vg.rs`.
- Run paired `swole` benchmarks on x86_64 (including `azure-x64` / `fedora` AVX-512) to confirm published `docs/benchmarks.md` rows stay within `AGENTS.md`'s 20% budget.
- Verify with `just prove lean --changed`, `admin/ledger check`, and `just ci`.

## Hosts

- linux - Lean proof checking, `admin/prove bytes`, and AVX-512 benchmarking run on Linux (`azure-x64` or `fedora`)

## Related

- [Replace x86_64 AES-NI CTR/block intrinsics with assembly and clean up apply_by8](/quest/m1/foundations/simd-to-asm/x86-aes-gcm.md) - parallel AES-NI Slice 4 sibling
- [Replace x86_64 SSSE3/bitsliced composed AES-GCM loop](/quest/m1/foundations/simd-to-asm/x86-aes-gcm-composed.md) - parallel `composed` loop sibling
- [Drop already-measured <20% x86_64 VG routines and proofs](/quest/m0/proof-speed/prune-vg-proofs/drop-x86-64-under-20pct.md) - deletes `aes_gcm_vg.rs` and `VgAesGcmModel.lean` under the 20% bar
- [Discharge open assumptions on x86_64 AES-GCM theorems](/quest/m1/foundations/discharge-tls13-assumptions/aead.md) - coordinates `LazyVgKey`
- [Replace bespoke ABI bindings with one generic calling-convention descriptor per architecture](/quest/m1/foundations/generic-abi-descriptor.md) - supplies `SysV` `CallDesc` and retires `VaesInitBinding.lean`
